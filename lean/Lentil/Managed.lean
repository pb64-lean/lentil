import Std.Sync.Mutex
import Lentil.Cleanup

/-! Transport-independent ownership using ordinary IO and retained Lean tasks. -/
namespace Lentil

structure CleanupFailure where
  resource : String
  phase : CleanupPhase
  error : String
  deriving BEq, Repr, Inhabited

structure CloseReport where
  failures : Array CleanupFailure := #[]
  /-- A drain failed; dependencies have deliberately not been released. -/
  releasesDeferred : Bool := false
  deriving BEq, Repr, Inhabited

def CloseReport.throwIfFailed (report : CloseReport) : IO Unit := do
  unless report.failures.isEmpty do
    throw <| IO.userError s!"managed cleanup failed: {repr report.failures}"

/-- Stop admission, join outstanding work, then release underlying handles.
Hooks must not recursively acquire in, or close, their owning scope. Each hook
must finish; a deadline cannot safely abandon retained work. -/
structure ResourceHooks where
  quiesce : IO Unit := pure ()
  drain : IO Unit := pure ()
  release : IO Unit := pure ()

private def onceHook (hook : IO Unit) : IO (IO Unit) := do
  let started ← IO.mkRef false
  let result ← IO.Promise.new
  return do
    unless ← started.swap true do
      result.resolve (← hook.toBaseIO)
    EIO.ofExcept (← IO.wait result.result!)

/-- Run each phase at most once. Call this once per shared handle and give all
aliases the returned hooks. Concurrent calls join the first call to that phase
and observe the same outcome, including any error. In particular a failed
guarded drain stays failed on `resumeClose`. Use a single managed provider for
retryable drains. These guards do not extend the handle's lifetime. -/
def ResourceHooks.once (hooks : ResourceHooks) : IO ResourceHooks := do
  return ⟨← onceHook hooks.quiesce, ← onceHook hooks.drain, ← onceHook hooks.release⟩

/-- An acquired value plus its ownership obligations. An acquisition action
that throws before returning must clean its own partial acquisition.

Every ordinary or managed provider returning a `Resource α` must convey
independent ownership. Never return the same unguarded handle from two
providers. To share a resource, register one managed provider and inject its
value `α`, or explicitly guard shared cleanup with `ResourceHooks.once`. -/
structure Resource (α : Type) where
  value : α
  hooks : ResourceHooks := {}

inductive Lifecycle where
  | starting | ready | closing | drainFailed | closed
  deriving BEq, Repr, Inhabited

structure Health where
  live : Bool
  ready : Bool
  lifecycle : Lifecycle
  deriving BEq, Repr

private structure Registration where
  name : String
  hooks : ResourceHooks
  rollbackOnly : Bool

private structure ScopeState where
  lifecycle : Lifecycle := .starting
  resources : Array Registration := #[]
  inFlight : Nat := 0
  settled : Option (IO.Promise Unit) := none
  completion : Option (IO.Promise CloseReport) := none

private def ScopeState.isOpen (state : ScopeState) : Bool :=
  state.lifecycle == .starting || state.lifecycle == .ready

/-- The mutex protects state transitions only. Registration order must be
dependency-first, as enforced by generated contexts. -/
structure Scope where
  private mk ::
  private state : Std.Mutex ScopeState

namespace Scope

def new : IO Scope := return ⟨← Std.Mutex.new {}⟩

def health (scope : Scope) : IO Health := scope.state.atomically do
  let lifecycle := (← get).lifecycle
  return {
    lifecycle, live := lifecycle != .closed && lifecycle != .drainFailed,
    ready := lifecycle == .ready }

def markReady (scope : Scope) : IO Unit := scope.state.atomically do
  let state ← get
  unless state.isOpen do
    throw <| IO.userError "cannot mark a closing or closed scope ready"
  set { state with lifecycle := .ready }

private def clean (resources : Array Registration) (resume : Bool) : IO CloseReport := do
  let completed ← (Cleanup.program resources.toList resume).interpret fun action => do
    try
      let hooks := action.resource.hooks
      match action.phase with
      | .quiesce => hooks.quiesce
      | .drain => hooks.drain
      | .release => hooks.release
      return none
    catch error => return some error.toString
  let result := completed.val
  let failures := result.events.filterMap fun event =>
    event.error.map fun error =>
      { resource := event.action.resource.name, phase := event.action.phase, error : CleanupFailure }
  return { failures := failures.toArray, releasesDeferred := result.releasesDeferred }

private def finishAcquisition : Std.AtomicT ScopeState IO Unit := do
  let state ← get
  let inFlight := state.inFlight - 1
  set { state with inFlight }
  if inFlight == 0 then
    if let some settled := state.settled then settled.resolve ()

private def acquireImpl (scope : Scope) (name : String) (action : IO (Resource α))
    (rollbackOnly : Bool) : IO (Resource α) := do
  let rejected := IO.userError s!"cannot acquire {name}: scope is closing or closed"
  scope.state.atomically do
    let state ← get
    unless state.isOpen do throw rejected
    set { state with inFlight := state.inFlight + 1 }
  let resource ← try action catch error =>
    scope.state.atomically finishAcquisition
    throw error
  let entry : Registration := ⟨name, resource.hooks, rollbackOnly⟩
  scope.state.atomically do
    -- Our in-flight reservation keeps close from taking its cleanup snapshot
    -- until this registration is visible, even if admission has stopped.
    modify fun state => { state with resources := state.resources.push entry }
    finishAcquisition
    unless (← get).isOpen do throw rejected
    return resource

/-- Run the action outside the mutex and register every returned resource.
If close wins the race to registration, leave the resource in the scope's
cleanup order and fail the acquisition. Use `tryAdopt` for an existing handle,
since rejection can also occur before the action runs. -/
def acquire (scope : Scope) (name : String) (action : IO (Resource α)) : IO α := do
  let resource ← scope.acquireImpl name action (rollbackOnly := false)
  return resource.value

/-- Atomically transfer an existing handle to an open scope. On `true` the
scope owns cleanup. On `false` the caller retains ownership and must clean up.
Each phase runs in reverse registration order, so no earlier registration
may depend on this handle. -/
def tryAdopt (scope : Scope) (name : String) (resource : Resource α) : IO Bool :=
  scope.state.atomically do
    unless (← get).isOpen do return false
    let entry : Registration := ⟨name, resource.hooks, false⟩
    modify fun state => { state with resources := state.resources.push entry }
    return true

/-- Keep an ordinary resource in construction order until a successful build
transfers it to the caller. Used by generated managed contexts. -/
def Internal.acquireForRollback (scope : Scope) (name : String) (action : IO (Resource α)) :
    IO (Resource α) :=
  scope.acquireImpl name action (rollbackOnly := true)

private def closeImpl (scope : Scope) (resume : Bool) : IO CloseReport := do
  let (completion, owned) ← scope.state.atomically do
    let state ← get
    let retry := resume && state.lifecycle == .drainFailed
    if !retry then
      if let some completion := state.completion then return (completion, none)
    let completion ← IO.Promise.new
    let settled ← if state.inFlight == 0 then pure none else some <$> IO.Promise.new
    set { state with lifecycle := .closing, settled, completion := some completion }
    return (completion, some (settled, retry))
  if let some (settled, retry) := owned then
    if let some pending := settled then IO.wait pending.result!
    let resources ← scope.state.atomically do return (← get).resources
    let report ← clean resources retry
    scope.state.atomically do modify fun state => {
      state with
      lifecycle := if report.releasesDeferred then .drainFailed else .closed
      resources := if report.releasesDeferred then resources else #[], settled := none }
    completion.resolve report
    return report
  else
    IO.wait completion.result!

/-- Exactly one caller cleans up; repeated/concurrent callers join one report.
Every quiesce and drain is attempted, but any failed drain withholds ALL releases
and retains the hooks. This prevents closing dependencies beneath live work.
Release errors are reported without retrying potentially consumed handles. -/
def close (scope : Scope) : IO CloseReport := scope.closeImpl false

/-- Explicitly resume after a deferred release: rerun all drains (which must
support repeated joining), then release once if every drain succeeds. Quiesce
is not repeated. Concurrent callers join the new close attempt. Otherwise this
is equivalent to close. The caller must arrange progress before retrying. -/
def resumeClose (scope : Scope) : IO CloseReport := scope.closeImpl true

/-- Retain a task, request cooperative stop at quiesce, and join it at drain.
`stop` must unblock the action: `IO.cancel` does not interrupt arbitrary blocking
IO. A failed task is reported after joining, during release, never swallowed. -/
def spawn (scope : Scope) (name : String) (action stop : IO Unit) :
    IO (Task (Except IO.Error Unit)) :=
  scope.acquire name do
    let task ← IO.asTask action
    -- Joining a failed task is safe, but must still report the task error. A
    -- release hook reports it after all drains establish ownership settlement.
    return { value := task, hooks := {
      quiesce := stop
      drain := do discard <| IO.wait task
      release := do IO.ofExcept (← IO.wait task) } }

end Scope

structure Application (α : Type) where
  value : α
  scope : Scope

def Application.close (app : Application α) : IO CloseReport := app.scope.close

/-- A checked failed build retains its rollback owner for explicit recovery. -/
structure BuildFailure where
  error : IO.Error
  cleanup : CloseReport
  scope : Scope

def tryBuildManaged (build : Scope → IO α) : IO (Except BuildFailure (Application α)) := do
  let scope ← Scope.new
  try
    let value ← build scope
    scope.state.atomically do
      let state ← get
      unless state.isOpen do
        throw <| IO.userError "cannot finish managed build: scope is closing or closed"
      set { state with resources := state.resources.filter (!·.rollbackOnly) }
      return .ok ⟨value, scope⟩
  catch error =>
    return .error { error, cleanup := ← scope.close, scope }

/-- Process-fatal startup convenience. Roll back registered resources and
preserve errors in the diagnostic. For recoverable startup, use tryBuildManaged
so a failed drain returns its retained scope rather than only an IO error. -/
def buildManaged (build : Scope → IO α) : IO (Application α) := do
  match ← tryBuildManaged build with
  | .ok app => return app
  | .error failure =>
    if failure.cleanup.failures.isEmpty then throw failure.error
    throw <| IO.userError s!"{failure.error}; rollback failures: {repr failure.cleanup}"

/-- Bracket an application, preserving both body and cleanup failures. -/
def Application.use (app : Application α) (body : α → IO β) : IO β := do
  let result ← (try pure (Except.ok (← body app.value))
    catch error => pure (Except.error error) : IO (Except IO.Error β))
  let report ← app.close
  match result with
  | .ok value => report.throwIfFailed; return value
  | .error error =>
    if report.failures.isEmpty then throw error
    throw <| IO.userError s!"{error}; cleanup failures: {repr report.failures}"

end Lentil
