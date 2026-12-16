import Lentil.Managed

open Lentil

-- With one worker, a close blocked on the acquisition mutex would prevent
-- the task needed by the acquisition from ever running.
private def testAcquireClose (fail : Bool) : IO Unit := do
  let scope ← Scope.new
  let events ← Std.Mutex.new (#[] : Array String)
  let emit := fun event => events.atomically do modify (·.push event)
  let stopped ← IO.Promise.new
  let _ ← scope.acquire "db" (pure { value := (), hooks := {
    quiesce := do emit "db.quiesce"; stopped.resolve ()
    drain := emit "db.drain"
    release := emit "db.release" } })
  let entered ← IO.Promise.new
  let closingStarted ← IO.Promise.new
  let closing ← IO.asTask do
    IO.wait entered.result!
    closingStarted.resolve ()
    scope.close
  let result ← (scope.acquire "slow" do
    entered.resolve ()
    IO.wait closingStarted.result!
    let work ← IO.asTask (emit "work")
    IO.ofExcept (← IO.wait work)
    while (← scope.health).lifecycle == .starting do IO.sleep 1
    if fail then throw <| IO.userError "acquisition failed"
    return { value := (), hooks := {
      quiesce := emit "slow.quiesce"
      -- This join can finish only if close quiesces the entire scope first.
      drain := do emit "slow.drain"; IO.wait stopped.result!
      release := emit "slow.release" } }).toBaseIO
  let .error error := result | throw <| IO.userError "acquisition succeeded during close"
  let expectedError := if fail then "acquisition failed" else "cannot acquire slow"
  unless error.toString.contains expectedError do throw error
  (← IO.ofExcept (← IO.wait closing)).throwIfFailed
  let expected := if fail then #["work", "db.quiesce", "db.drain", "db.release"]
    else #["work", "slow.quiesce", "db.quiesce", "slow.drain", "db.drain",
           "slow.release", "db.release"]
  let actual ← events.atomically get
  unless actual == expected do throw <| IO.userError s!"unexpected cleanup order: {actual}"

private def testTryAdopt : IO Unit := do
  let scope ← Scope.new
  let releases ← Std.Mutex.new (#[] : Array String)
  let release := fun name => releases.atomically do modify (·.push name)
  let adopt := fun name => do
    let handle : Resource Unit := { value := (), hooks := { release := release name } }
    let accepted ← scope.tryAdopt name handle
    unless accepted do handle.hooks.release
    return accepted
  let closing ← IO.Promise.new
  let proceed ← IO.Promise.new
  scope.acquire "first" (pure { value := (), hooks := {
    quiesce := do closing.resolve (); IO.wait proceed.result!
    release := release "first" } })
  let starting ← adopt "starting"
  scope.markReady
  let ready ← adopt "ready"
  let closer ← IO.asTask scope.close
  IO.wait closing.result!
  let during ← adopt "closing"
  proceed.resolve ()
  (← IO.ofExcept (← IO.wait closer)).throwIfFailed
  let after ← adopt "closed"
  (← scope.close).throwIfFailed
  unless starting && ready && !during && !after do
    throw <| IO.userError "adoption must transfer ownership exactly while open"
  let actual ← releases.atomically get
  unless actual == #["closing", "ready", "starting", "first", "closed"] do
    throw <| IO.userError s!"unexpected adoption releases: {actual}"

-- A second scope or a retry must observe the failed drain and retain its releases.
private def testSharedDrain : IO Unit := do
  let events ← Std.Mutex.new (#[] : Array String)
  let emit := fun event => events.atomically do modify (·.push event)
  let callers ← (List.range 16).mapM fun _ => IO.Promise.new (α := Unit)
  let hooks ← ResourceHooks.once {
    quiesce := emit "quiesce"
    drain := do
      emit "drain"
      -- Keep the first drain pending until every scope has reached the guard.
      for caller in callers do IO.wait caller.result!
      throw <| IO.userError "busy"
    release := emit "release" }
  let closers ← callers.mapM fun caller => IO.asTask do
    let scope ← Scope.new
    let hooks := { hooks with drain := do caller.resolve (); hooks.drain }
    scope.acquire "shared" (pure { value := (), hooks })
    let report ← scope.close
    unless report.releasesDeferred && report.failures == #[⟨"shared", .drain, "busy"⟩] &&
        (← scope.resumeClose) == report do
      throw <| IO.userError "guarded drain failure was lost"
  for closer in closers do IO.ofExcept (← IO.wait closer)
  unless (← events.atomically get) == #["quiesce", "drain"] do
    throw <| IO.userError "guarded hooks repeated or released after drain failure"

def main : IO Unit := do
  testAcquireClose false
  testAcquireClose true
  testTryAdopt
  testSharedDrain
