import Lentil
import Test.OrdinaryRegistration
import Test.ManagedRegistration

open Lentil

-- The ordinary registration must not hide the imported managed registration.
/-- error: [lentil] managed resources require make_managed_context -/
#guard_msgs in
make_context Unowned

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

private def expectFailure (action : IO α) (fragment : String) : IO Unit := do
  let error ← try
    let _ ← action
    pure none
  catch error => pure (some error.toString)
  match error with
  | none => throw <| IO.userError s!"expected error containing {fragment}"
  | some message => check ((message.splitOn fragment).length > 1) message

abbrev Events := Std.Mutex (Array String)
private def emit (events : Events) (value : String) : IO Unit :=
  events.atomically do modify (·.push value)
private def eventsOf (events : Events) : IO (Array String) := events.atomically get

-- Exercise the public three-argument hook constructor across modules.
private def trackedHooks (events : Events) (name : String) : ResourceHooks :=
  ⟨emit events s!"{name}.quiesce", emit events s!"{name}.drain", emit events s!"{name}.release"⟩

private def runHooks (hooks : ResourceHooks) : IO Unit := do
  let ⟨q, d, r⟩ := hooks
  q
  d
  r

private def tracked (events : Events) (name : String) : IO (Resource String) := do
  emit events s!"{name}.acquire"
  return { value := name, hooks := trackedHooks events name }

structure Database where name : String
structure Endpoint where database : Database

initialize compositionEvents : Events ← Std.Mutex.new #[]

@[lentil_managed] def database : IO (Resource Database) := do
  let resource ← tracked compositionEvents "db"
  return { value := ⟨resource.value⟩, hooks := resource.hooks }

@[lentil_managed] def endpoint (db : Database) : IO (Resource Endpoint) := do
  let resource ← tracked compositionEvents "endpoint"
  return { value := ⟨db⟩, hooks := resource.hooks }

validate_beans
namespace Demo
@[lentil] def tryBuild : Nat := 17
make_managed_context Context
end Demo

/-- error: [lentil] managed resources require make_managed_context -/
#guard_msgs in
def leaking : IO Endpoint := wire Endpoint

-- Guard once before sharing. The ordinary provider runs first here.
@[lentil] def ordinaryResource (ep : Endpoint) : IO (Resource String) := do
  return { value := ep.database.name, hooks := ← (trackedHooks compositionEvents "ordinary").once }

@[lentil_managed] def sharedResource (ordinary : Resource String) : IO (Resource String) :=
  pure ordinary

initialize ownershipEvents : Events ← Std.Mutex.new #[]
initialize cache : IO.Ref (Option (Resource Bool)) ← IO.mkRef none

-- The managed provider runs first here. Both lookups read the same guarded handle.
private def readCache : IO (Resource Bool) := do
  let some handle ← cache.get | throw <| IO.userError "empty resource cache"
  return handle
@[lentil_managed] def managedCached : IO (Resource Bool) := readCache
@[lentil] def cached : IO (Resource Bool) := readCache

@[lentil] def original : Resource (Option Unit) :=
  { value := some (), hooks := { release := emit ownershipEvents "original" } }

@[lentil_managed] def replacement (ordinary : Resource (Option Unit)) : IO (Resource (Option Unit)) := do
  let closeNew := emit ownershipEvents "new"
  return { ordinary with hooks := { ordinary.hooks with release := closeNew } }

initialize permitEvents : Events ← Std.Mutex.new #[]
private def giveBack : IO Unit := emit permitEvents "give"

-- The compiler can hoist this closed literal even though every take needs a give.
private def takePermit : IO (Resource Unit) := do
  emit permitEvents "take"
  return { value := (), hooks := { release := giveBack } }

@[lentil] def ordinaryPermit : IO (Resource Unit) := takePermit
@[lentil_managed] def managedPermit : IO (Resource Unit) := takePermit

make_managed_context OwnershipContext

structure Broken where value : Nat
@[lentil] def broken (_ordinary : Resource String) (_shared : String)
    (_cached : Bool) (_replacement : Option Unit) (_ordinaryPermit : Resource Unit)
    (_managedPermit : Unit) : IO Broken :=
  throw <| IO.userError "plain dependent startup failed"
make_managed_context BrokenContext

private def testComposition : IO Unit := do
  let app ← Demo.Context.build
  check (app.value.tryBuild_2 == 17) "managed builder name collided with a field"
  check (app.value.endpoint.database.name == "db") "managed dependency wiring"
  let endpoint : Endpoint := Lentil.get app.value
  check (endpoint.database.name == "db") "typed managed access"
  let ordinary : Resource (IO.Ref Bool) := Lentil.get app.value
  let managed : IO.Ref Bool := Lentil.get app.value
  check (!(← managed.get)) "imported managed value released before close"
  check (!(← app.scope.health).ready && (← app.scope.health).live) "startup health"
  app.scope.markReady
  check (← app.scope.health).ready "ready health"
  let report ← app.close
  check report.failures.isEmpty "normal cleanup"
  check ((← managed.get) && !(← ordinary.value.get)) "incorrect imported resource ownership"
  ordinary.hooks.release
  check ((← eventsOf compositionEvents) == #["db.acquire", "endpoint.acquire",
    "endpoint.quiesce", "db.quiesce", "endpoint.drain", "db.drain",
    "endpoint.release", "db.release"]) "phase/dependency ordering"
  check (!(← app.scope.health).ready && !(← app.scope.health).live) "closed health"
  check ((← app.close) == report) "idempotent report"
  expectFailure (app.scope.markReady) "cannot mark"
  expectFailure (app.scope.acquire "late" (tracked compositionEvents "late")) "cannot acquire"
  match ← Demo.Context.tryBuild with
  | .ok checked => (← checked.close).throwIfFailed
  | .error failure => throw failure.error

private def resetResources : IO Unit := do
  compositionEvents.atomically (set (#[] : Array String))
  ownershipEvents.atomically (set (#[] : Array String))
  permitEvents.atomically (set (#[] : Array String))
  cache.set (some { value := true, hooks := ← (trackedHooks ownershipEvents "cached").once })

private def testOwnership : IO Unit := do
  resetResources
  let app ← OwnershipContext.build
  let ordinary := app.value.ordinaryResource
  check (app.value.sharedResource == ordinary.value) "managed alias lost its ordinary dependency"
  check (app.value.managedCached && app.value.cached.value) "cached resource not shared"
  (← app.close).throwIfFailed
  check ((← eventsOf permitEvents) == #["take", "take", "give"]) "managed permit was not released"
  runHooks app.value.ordinaryPermit.hooks
  let both := #["take", "take", "give", "give"]
  check ((← eventsOf permitEvents) == both) "ordinary permit was not transferred to the caller"
  let shared := #["db.acquire", "endpoint.acquire",
    "ordinary.quiesce", "endpoint.quiesce", "db.quiesce",
    "ordinary.drain", "endpoint.drain", "db.drain",
    "ordinary.release", "endpoint.release", "db.release"]
  let cached := #["cached.quiesce", "cached.drain", "new", "cached.release"]
  check ((← eventsOf compositionEvents) == shared) "managed alias did not run its hooks"
  check ((← eventsOf ownershipEvents) == cached) "close lost cached or updated hooks"
  runHooks ordinary.hooks
  runHooks app.value.cached.hooks
  runHooks app.value.original.hooks
  (← app.close).throwIfFailed
  check ((← eventsOf compositionEvents) == shared) "repeated shared cleanup"
  check ((← eventsOf ownershipEvents) == cached.push "original")
    "repeated cached cleanup or lost independent original"

  resetResources
  expectFailure BrokenContext.build "plain dependent startup failed"
  check ((← eventsOf permitEvents) == both) "rollback lost an independent permit"
  check ((← eventsOf compositionEvents) == shared) "rollback must clean the alias exactly once"
  check ((← eventsOf ownershipEvents) ==
    #["cached.quiesce", "cached.drain", "new", "original", "cached.release"])
    "rollback must clean the cached handle once and run both distinct releases"

  resetResources
  let app ← OwnershipContext.build
  check (← app.scope.tryAdopt "ordinary permit" app.value.ordinaryPermit)
    "open application refused the ordinary permit"
  (← app.close).throwIfFailed
  check ((← eventsOf permitEvents) == both) "adoption lost the transferred permit"
  runHooks app.value.original.hooks

private def testRollback : IO Unit := do
  let events ← Std.Mutex.new #[]
  expectFailure (buildManaged fun scope => do
    let _ ← scope.acquire "db" (tracked events "db")
    let _ ← scope.acquire "broken" (throw <| IO.userError "acquisition failed" : IO (Resource Unit))
    pure ()) "acquisition failed"
  check ((← eventsOf events) == #["db.acquire", "db.quiesce", "db.drain", "db.release"])
    "failed acquisition rollback"
  expectFailure (buildManaged fun scope => do
    let _ ← scope.acquire "broken cleanup" (pure { value := (), hooks := {
      release := throw <| IO.userError "release failed" } })
    throw <| IO.userError "startup failed" : IO (Application Unit)) "rollback failures"

private def testJoinedClose : IO Unit := do
  let scope ← Scope.new
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let count ← Std.Mutex.new (0 : Nat)
  let failDrain ← Std.Mutex.new true
  let released ← Std.Mutex.new false
  let _ ← scope.acquire "gated" (pure { value := (), hooks := {
    quiesce := do
      count.atomically do modify (· + 1)
      entered.resolve ()
      IO.wait release.result!
      throw <| IO.userError "quiesce failure"
    drain := do
      if ← failDrain.atomically get then throw <| IO.userError "drain failure"
    release := released.atomically (set true) } })
  scope.markReady
  let first ← IO.asTask scope.close
  IO.wait entered.result!
  check (!(← scope.health).ready && (← scope.health).live) "quiescing health"
  let rest ← (List.range 20).mapM fun _ => IO.asTask scope.close
  for task in rest do check (!(← IO.hasFinished task)) "close did not join owner"
  release.resolve ()
  let expected ← IO.ofExcept (← IO.wait first)
  check (expected.failures.size == 2 && expected.releasesDeferred) "failed drain did not defer release"
  check (expected.failures.map (·.phase) == #[.quiesce, .drain]) "failure phases"
  check (expected.failures.all (·.resource == "gated")) "failure ownership"
  for task in rest do
    check ((← IO.ofExcept (← IO.wait task)) == expected) "concurrent close report mismatch"
  check ((← count.atomically get) == 1) "duplicate cleanup"
  check ((← scope.close) == expected) "repeat failed cleanup report"
  check (!(← released.atomically get)) "dependencies released under unsettled work"
  failDrain.atomically (set false)
  (← scope.resumeClose).throwIfFailed
  check (← released.atomically get) "deferred dependencies not released after recovery"
  check ((← count.atomically get) == 1) "resume repeated quiesce"
  check ((← scope.close).failures.isEmpty) "successful recovery was not idempotent"

private def testAcquireCloseRace (failed : String) : IO Unit := do
  let scope ← Scope.new
  let events ← Std.Mutex.new #[]
  let canDrain ← Std.Mutex.new false
  let hooks := fun name => { trackedHooks events name with
    drain := do
      emit events s!"{name}.drain"
      if name == failed && !(← canDrain.atomically get) then throw <| IO.userError "busy" }
  let _ ← scope.acquire "db" (pure { value := (), hooks := hooks "db" })
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let acquiring ← IO.asTask <| scope.acquire "slow" do
    entered.resolve ()
    IO.wait release.result!
    return { value := 42, hooks := hooks "slow" }
  IO.wait entered.result!
  let closing ← IO.asTask scope.close
  while (← scope.health).lifecycle == .starting do IO.sleep 1
  check (!(← IO.hasFinished closing)) "close abandoned acquisition"
  expectFailure (scope.acquire "late" (tracked events "late")) "cannot acquire late"
  check (← eventsOf events).isEmpty "cleanup or new acquisition started before settlement"
  release.resolve ()
  expectFailure (IO.ofExcept (← IO.wait acquiring)) "cannot acquire slow"
  let report ← IO.ofExcept (← IO.wait closing)
  check (report.releasesDeferred && report.failures == #[⟨failed, .drain, "busy"⟩])
    "close lost a drain failure"
  let first := #["slow.quiesce", "db.quiesce", "slow.drain", "db.drain"]
  check ((← eventsOf events) == first) "a failed drain must withhold every release"
  canDrain.atomically (set true)
  (← scope.resumeClose).throwIfFailed
  check ((← eventsOf events) == first ++ #["slow.drain", "db.drain", "slow.release", "db.release"])
    "resume lost the rejected resource or repeated quiesce"

private def testBuildCloseRace : IO Unit := do
  let events ← Std.Mutex.new #[]
  let quiescing ← IO.Promise.new
  let returning ← IO.Promise.new
  let resume ← IO.Promise.new
  let building ← IO.asTask <| tryBuildManaged fun scope => do
    let handle ← Scope.Internal.acquireForRollback scope "ordinary" do
      return { value := (), hooks := { trackedHooks events "ordinary" with
        quiesce := do
          emit events "ordinary.quiesce"
          quiescing.resolve ()
          IO.wait resume.result! } }
    let closing ← IO.asTask scope.close
    IO.wait quiescing.result!
    let late ← (Scope.Internal.acquireForRollback scope "late" (tracked events "late")).toBaseIO
    returning.resolve closing
    expectFailure (IO.ofExcept late) "cannot acquire late"
    return handle
  let closing ← IO.wait returning.result!
  check (!(← IO.hasFinished closing)) "build did not overlap close"
  resume.resolve ()
  let .error failure ← IO.ofExcept (← IO.wait building)
    | throw <| IO.userError "build handed out a closing application"
  check (failure.error.toString.contains "cannot finish managed build") "unexpected build error"
  let report ← IO.ofExcept (← IO.wait closing)
  report.throwIfFailed
  check (failure.cleanup == report) "build did not join close"
  expectFailure (failure.scope.acquire "closed" (tracked events "closed")) "cannot acquire closed"
  check ((← eventsOf events) == #["ordinary.quiesce", "ordinary.drain", "ordinary.release"])
    "ownership transfer raced rollback"

private def testTasks : IO Unit := do
  let scope ← Scope.new
  let stop ← IO.Promise.new
  let finished ← Std.Mutex.new false
  let task ← scope.spawn "worker" (do
    IO.wait stop.result!
    finished.atomically (set true)) (stop.resolve ())
  (← scope.close).throwIfFailed
  check (← IO.hasFinished task) "close did not join worker"
  check (← finished.atomically get) "worker did not finish"
  let scope ← Scope.new
  let _ ← scope.spawn "failed worker" (throw <| IO.userError "worker failed") (pure ())
  let report ← scope.close
  check (!report.releasesDeferred && report.failures.map (·.phase) == #[.release])
    "a joined task failure should be reported during release"

private def testCheckedRecovery : IO Unit := do
  let canDrain ← Std.Mutex.new false
  let released ← Std.Mutex.new false
  let result ← tryBuildManaged (α := Unit) fun scope => do
    let _ ← scope.acquire "retained database" (pure { value := (), hooks := {
      drain := do
        unless ← canDrain.atomically get do throw <| IO.userError "owner still alive"
      release := released.atomically (set true) } })
    throw <| IO.userError "startup failed"
  match result with
  | .ok _ => throw <| IO.userError "checked build unexpectedly succeeded"
  | .error failure =>
    check failure.cleanup.releasesDeferred "checked startup lost deferred owner"
    check (!(← released.atomically get)) "failed rollback released live dependency"
    canDrain.atomically (set true)
    (← failure.scope.resumeClose).throwIfFailed
    check (← released.atomically get) "checked startup recovery did not release"
  let scope ← Scope.new
  let released ← Std.Mutex.new false
  let _ ← scope.acquire "last" (pure { value := (), hooks := {
    release := released.atomically (set true) } })
  let _ ← scope.acquire "first" (pure { value := (), hooks := {
    release := throw <| IO.userError "release error" } })
  let report ← scope.close
  check (report.failures.size == 1 && !report.releasesDeferred) "release error report"
  check (← released.atomically get) "one failed release skipped independent cleanup"

private def testDrainBarrier : IO Unit := do
  for failedIndex in [:4] do
    let scope ← Scope.new
    let events ← Std.Mutex.new #[]
    let failDrain ← Std.Mutex.new true
    for index in [:4] do
      let _ ← scope.acquire s!"r{index}" (pure { value := (), hooks := {
        quiesce := do
          emit events s!"r{index}.quiesce"
          if index == 2 then throw <| IO.userError "quiesce error"
        drain := do
          emit events s!"r{index}.drain"
          if index == failedIndex && (← failDrain.atomically get) then
            throw <| IO.userError "drain error"
        release := do
          emit events s!"r{index}.release"
          if index == 2 then throw <| IO.userError "release error" } })
    let quiesced := #["r3.quiesce", "r2.quiesce", "r1.quiesce", "r0.quiesce"]
    let drained := #["r3.drain", "r2.drain", "r1.drain", "r0.drain"]
    let released := #["r3.release", "r2.release", "r1.release", "r0.release"]
    let report ← scope.close
    check (report.releasesDeferred && report.failures.size == 2) "drain barrier report"
    check ((← eventsOf events) == quiesced ++ drained) "failed drain phase ordering"
    events.atomically (set (#[] : Array String))
    let retry ← scope.resumeClose
    check (retry.releasesDeferred && retry.failures.size == 1) "repeated failed drain report"
    check ((← eventsOf events) == drained) "failed resume repeated quiesce or released"
    events.atomically (set (#[] : Array String))
    failDrain.atomically (set false)
    let finished ← scope.resumeClose
    check (!finished.releasesDeferred && finished.failures.size == 1) "release error report"
    check (finished.failures[0]!.phase == .release) "release failure phase"
    check ((← eventsOf events) == drained ++ released) "resumed release order"
    check ((← scope.close) == finished) "completed report changed"
    check ((← eventsOf events) == drained ++ released) "completed hooks ran twice"
  let scope ← Scope.new
  let released ← Std.Mutex.new false
  let _ ← scope.acquire "quiesce error" (pure { value := (), hooks := {
    quiesce := throw <| IO.userError "quiesce error"
    release := released.atomically (set true) } })
  let report ← scope.close
  check (!report.releasesDeferred && report.failures.size == 1) "quiesce-only failure report"
  check (← released.atomically get) "quiesce error withheld safe release"

private def testLargeScope : IO Unit := do
  let scope ← Scope.new
  let calls ← Std.Mutex.new (0 : Nat)
  let count : IO Unit := calls.atomically do modify (· + 1)
  for index in [:16384] do
    let _ ← scope.acquire s!"resource{index}" (pure { value := (), hooks := {
      quiesce := count, drain := count, release := count } })
  (← scope.close).throwIfFailed
  check ((← calls.atomically get) == 3 * 16384) "large scope hook count"

def main : IO Unit := do
  testComposition
  testOwnership
  testRollback
  testCheckedRecovery
  testDrainBarrier
  testLargeScope
  for _ in [:30] do
    testJoinedClose
    testAcquireCloseRace "slow"
    testAcquireCloseRace "db"
    testBuildCloseRace
    testTasks
  let app ← buildManaged fun _ => pure ()
  expectFailure (app.use fun _ => throw <| IO.userError "body failed" : IO Unit) "body failed"
  check (!(← app.scope.health).live) "body failure did not close"
  let app ← buildManaged fun scope =>
    scope.acquire "failing release" (pure { value := (), hooks := {
      release := throw <| IO.userError "release error" } })
  expectFailure (app.use fun _ => throw <| IO.userError "body failed" : IO Unit) "body failed; cleanup failures"
  IO.println "managed lifecycle: all tests passed"
