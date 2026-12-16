import Lentil.Managed
import Std.Async.Signal
import Std.Internal.UV.Timer

namespace Lentil

/-- Optional libuv-backed SIGINT/SIGTERM adapter. Polling creates no unjoinable
continuation tasks. Ownership retains each waiter until release. Acquire and
release in ordinary IO, outside synchronous task continuations, since rollback
and final release can wait for the event loop. Coordinate these signals through
Lean's waiters. Other event loops and direct disposition changes are outside
this synchronization. SIGTERM delivery requires POSIX. -/
structure TerminationSignals where
  private mk ::
  private waiters : IO.Ref (Array Std.Async.Signal.Waiter)
  private pending : Array (Std.Async.AsyncTask Int)

namespace TerminationSignals

-- libuv resets a signal to SIG_DFL when its last watcher stops. Serialize
-- watcher starts and stops with the count and process-wide snapshot so a
-- pending acquisition cannot leave a gap with the default disposition.
private initialize listeners : Std.Mutex Nat ← Std.Mutex.new 0

-- Keep in sync with signal_actions.c.
private inductive ActionOp where
  | save | observe | restore

@[extern "lentil_signal_actions"]
private opaque signalActions (op : ActionOp) : BaseIO UInt32

private def updateActions (op : ActionOp) : IO Unit := do
  let err ← signalActions op
  if err != 0 then
    throw <| IO.Error.otherError err <| match op with
      | .save => "sigaction save"
      | .observe => "sigaction observe"
      | .restore => "sigaction restore"

-- Lean 4.35 resolves native timer promises on the libuv loop, under the
-- same recursive lock used by Signal.Waiter.wait and stop. A synchronous
-- continuation runs there *unless* the tick already happened, in which
-- case it runs inline before mapTask returns. Only arm it after registration.
-- The callback must be short and must never wait for a task or user code.
private def onLoop (action : BaseIO (Array String)) : IO (Array String) := do
  repeat
    let armed ← IO.mkRef false
    let timer ← Std.Internal.UV.Timer.mk 1 false
    let tick ← timer.next
    let done ← BaseIO.mapTask (t := tick.result?) (sync := true) fun result => do
      if result.isSome && (← armed.get) then return some (← action)
      return none
    armed.set true
    let outcome ← IO.wait done
    timer.stop
    if let some errors := outcome then return errors

private def stopWaiters (waiters : Array Std.Async.Signal.Waiter) : BaseIO (Array String) := do
  let mut errors := #[]
  for waiter in waiters do
    if let .error error ← waiter.stop.toBaseIO then errors := errors.push error.toString
  return errors

private def stopAll (waiters : Array Std.Async.Signal.Waiter) (last : Bool) :
    IO (Array String) := do
  unless last && !System.Platform.isWindows do return ← stopWaiters waiters
  try
    -- No other Lean waiter can start between libuv's reset and restoration.
    return ← onLoop do
      let before ← (updateActions .observe).toBaseIO
      let mut errors ← stopWaiters waiters
      if let .error error := before then errors := errors.push error.toString
      if let .error error ← (updateActions .restore).toBaseIO then
        errors := errors.push error.toString
      return errors
  catch error =>
    -- A timer setup failure still requires stopping every owned watcher.
    -- Never risk overwriting another waiter's handler from outside the loop.
    return (← stopWaiters waiters).push s!"cannot restore signal actions: {error}"

private def release (value : TerminationSignals) : IO Unit := listeners.atomically do
  -- A repeated raw release must not drop another listener's ownership.
  let owned ← value.waiters.swap #[]
  if owned.isEmpty then return
  modify (· - 1)
  let errors ← stopAll owned ((← get) == 0)
  unless errors.isEmpty do throw <| IO.userError s!"signal cleanup: {errors}"

def Internal.acquireWith
    (start : Std.Async.Signal → Std.Async.Signal.Waiter → IO (Std.Async.AsyncTask Int)) :
    IO (Resource TerminationSignals) := listeners.atomically do
  -- A catch sees the pre-try values of mutable locals. Keep ownership in a
  -- reference so even a start that installs a handler and then throws is covered.
  let waiters ← IO.mkRef #[]
  let mut pending := #[]
  let first := (← get) == 0
  if first then updateActions .save
  try
    for signal in #[Std.Async.Signal.sigint, .sigterm] do
      -- Keep the watcher active until release. A one-shot watcher can stop in
      -- its native callback while the release hook is stopping the same handle.
      -- The single wait below still records just the first delivery.
      let waiter ← Std.Async.Signal.Waiter.mk signal true
      waiters.modify (·.push waiter)
      pending := pending.push (← start signal waiter)
    let value := TerminationSignals.mk waiters pending
    modify (· + 1)
    return { value, hooks := { release := release value } }
  catch error =>
    let errors ← stopAll (← waiters.get) first
    unless errors.isEmpty do
      throw <| IO.userError s!"{error}; signal rollback: {errors}"
    throw error

def acquire : IO (Resource TerminationSignals) :=
  Internal.acquireWith fun _ waiter => waiter.wait

/-- First observed signal in registration order, or none. Simultaneous signals
have no ordering guarantee. -/
def poll (signals : TerminationSignals) : IO (Option Int) := do
  for pending in signals.pending do
    if ← IO.hasFinished pending then
      return some (← IO.ofExcept pending.get)
  return none

end TerminationSignals
end Lentil
