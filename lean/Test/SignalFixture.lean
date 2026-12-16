import Lentil
import Lentil.Signals

open Lentil

-- Let the shell inspect this process's live handlers at each boundary.
private def checkpoint (marker : String) : IO Unit := do
  IO.println marker
  (← IO.getStdout).flush
  discard (← IO.getStdin).getLine

private def testRollback : IO Unit := do
  let action := Lentil.TerminationSignals.Internal.acquireWith fun signal waiter => do
    let task ← waiter.wait
    if signal == .sigterm then
      checkpoint "SECOND WAIT"
      throw <| IO.userError "injected wait failure"
    return task
  match ← action.toBaseIO with
  | .error (.userError "injected wait failure") => checkpoint "ROLLED BACK"
  | .error error => throw error
  | .ok _ => throw <| IO.userError "expected signal acquisition to fail"

initialize cleanupEvents : IO.Ref (Array String) ← IO.mkRef #[]

private def trackedSignals (label : String) : IO (Resource TerminationSignals) := do
  let signals ← TerminationSignals.acquire
  let record := fun phase => cleanupEvents.modify (·.push (label ++ "." ++ phase))
  return { signals with hooks := {
    quiesce := do signals.hooks.quiesce; record "quiesce"
    drain := do signals.hooks.drain; record "drain"
    release := do signals.hooks.release; record "release" } }

@[lentil] def ordinarySignals : IO (Resource TerminationSignals) :=
  trackedSignals "ordinary"

@[lentil_managed] def managedSignals (_ordinary : Resource TerminationSignals) :
    IO (Resource TerminationSignals) :=
  trackedSignals "managed"

@[lentil] def failStartup (_signals : TerminationSignals) : IO Unit := do
  checkpoint "MIXED OPEN"
  throw <| IO.userError "startup failed"

make_managed_context SignalContext

private def testMixedRollback : IO Unit := do
  let .error failure ← SignalContext.tryBuild
    | throw <| IO.userError "expected mixed signal startup to fail"
  unless failure.error.toString == "startup failed" do throw failure.error
  failure.cleanup.throwIfFailed
  let events ← cleanupEvents.get
  unless events == #["managed.quiesce", "ordinary.quiesce", "managed.drain",
      "ordinary.drain", "managed.release", "ordinary.release"] do
    throw <| IO.userError s!"unexpected signal rollback order: {events}"
  checkpoint "MIXED ROLLED BACK"

-- Pause before the second listener starts its first watcher. Releasing the
-- first listener must not reset either disposition in this interval.
private def testConcurrentStart : IO Unit := do
  let first ← TerminationSignals.acquire
  let starting ← IO.Promise.new
  let releasing ← IO.Promise.new
  let release ← IO.asTask (prio := .dedicated) do
    IO.wait starting.result!
    releasing.resolve ()
    first.hooks.release
  let second ← TerminationSignals.Internal.acquireWith fun signal waiter => do
    if signal == .sigint then
      starting.resolve ()
      IO.wait releasing.result!
      checkpoint "STARTING"
    waiter.wait
  IO.ofExcept (← IO.wait release)
  second.hooks.release
  checkpoint "CONCURRENT CLOSED"

-- Run in a fresh process so the first Lentil acquisition sees libuv's
-- temporary handler. After both owners stop, SIGTERM must kill the process.
private def testExternalFirst (rollback : Bool) : IO Unit := do
  let other ← Std.Async.Signal.Waiter.mk .sigterm true
  discard other.wait
  checkpoint "EXTERNAL FIRST"
  if rollback then
    -- Let the original waiter disappear after the snapshot but before
    -- Lentil can start watching SIGTERM. Rollback owns only SIGINT.
    let result ← (TerminationSignals.Internal.acquireWith fun signal waiter => do
      if signal == .sigterm then
        other.stop
        throw <| IO.userError "before SIGTERM"
      waiter.wait).toBaseIO
    match result with
    | .error (.userError "before SIGTERM") => pure ()
    | .error error => throw error
    | .ok _ => throw <| IO.userError "expected partial startup failure"
  else
    let signals ← TerminationSignals.acquire
    other.stop
    checkpoint "LENTIL ONLY"
    signals.hooks.release
  checkpoint "BOTH CLOSED"

private def testLentilFirst (concurrent restart : Bool) : IO Unit := do
  let first ← TerminationSignals.acquire
  let other ← Std.Async.Signal.Waiter.mk .sigterm true
  let signal ← if concurrent then do
      -- Race the external start against final release. It must receive
      -- SIGTERM regardless of which operation the loop processes first.
      let starting ← IO.Promise.new
      let task ← IO.asTask (prio := .dedicated) do
        starting.resolve ()
        other.wait
      IO.wait starting.result!
      first.hooks.release
      IO.ofExcept (← IO.wait task)
    else do
      let signal ← other.wait
      first.hooks.release
      pure signal
  checkpoint "EXTERNAL READY"
  checkpoint s!"EXTERNAL RECEIVED {← signal.block}"
  -- Either rejoin the live watcher or start a separate watcher lifetime.
  -- Once the first watcher stops, its old SIG_IGN snapshot is obsolete.
  let active ← if restart then do
      other.stop
      checkpoint "EXTERNAL STOPPED"
      let next ← Std.Async.Signal.Waiter.mk .sigterm true
      discard next.wait
      checkpoint "EXTERNAL RESTARTED"
      pure next
    else pure other
  let second ← TerminationSignals.acquire
  active.stop
  second.hooks.release
  checkpoint "EXTERNAL CLOSED"

def main (args : List String) : IO Unit := do
  checkpoint "BASELINE"
  if args == ["external-first"] then return ← testExternalFirst false
  if args == ["external-rollback"] then return ← testExternalFirst true
  testRollback
  testMixedRollback
  testConcurrentStart
  -- Close two overlapping listeners in acquisition order. The second must
  -- still receive signals and restore the original disposition on release.
  let earlier ← TerminationSignals.acquire
  let app ← Lentil.buildManaged fun scope =>
    scope.acquire "termination signals" Lentil.TerminationSignals.acquire
  app.use fun signals => do
    earlier.hooks.release
    earlier.hooks.release
    IO.println "READY"
    (← IO.getStdout).flush
    repeat
      if let some signal ← signals.poll then
        checkpoint s!"RECEIVED {signal}"
        break
      IO.sleep 5
  checkpoint "CLOSED"
  testLentilFirst (concurrent := args == ["TERM"]) (restart := args == ["ignored"])
