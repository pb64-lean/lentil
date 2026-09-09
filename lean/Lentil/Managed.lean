import Std.Sync.Mutex

/-! Transport-independent ownership using ordinary IO and retained Lean tasks. -/
namespace Lentil

inductive CleanupPhase where
  | quiesce | drain | release
  deriving BEq, Repr, Inhabited

structure CleanupFailure where
  resource : String
  phase : CleanupPhase
  error : String
  deriving BEq, Repr, Inhabited

structure CloseReport where
  failures : Array CleanupFailure := #[]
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

/-- An acquired value plus its ownership obligations. An acquisition action
that throws before returning must clean its own partial acquisition. -/
structure Resource (α : Type) where
  value : α
  hooks : ResourceHooks := {}

inductive Lifecycle where
  | starting | ready | closing | closed
  deriving BEq, Repr, Inhabited

structure Health where
  live : Bool
  ready : Bool
  lifecycle : Lifecycle
  deriving BEq, Repr

private structure ScopeState where
  lifecycle : Lifecycle := .starting
  resources : Array (String × ResourceHooks) := #[]
  completion : Option (IO.Promise CloseReport) := none

/-- Construction is serialized against close. No cleanup runs under the state
mutex. Registration order must be dependency-first; generated contexts enforce it. -/
structure Scope where
  private mk ::
  private state : Std.Mutex ScopeState

namespace Scope

def new : IO Scope := return ⟨← Std.Mutex.new {}⟩

def health (scope : Scope) : IO Health := scope.state.atomically do
  let lifecycle := (← get).lifecycle
  return { lifecycle, live := lifecycle != .closed, ready := lifecycle == .ready }

def markReady (scope : Scope) : IO Unit := scope.state.atomically do
  let state ← get
  unless state.lifecycle == .starting || state.lifecycle == .ready do
    throw <| IO.userError "cannot mark a closing or closed scope ready"
  set { state with lifecycle := .ready }

/-- Acquire and register atomically with respect to close. The action must not
re-enter this scope. Close waits for in-progress acquisition to settle. -/
def acquire (scope : Scope) (name : String) (action : IO (Resource α)) : IO α :=
  scope.state.atomically do
    let state ← get
    unless state.lifecycle == .starting || state.lifecycle == .ready do
      throw <| IO.userError s!"cannot acquire {name}: scope is closing or closed"
    let resource ← action
    set { state with resources := state.resources.push (name, resource.hooks) }
    return resource.value

private def clean (resources : Array (String × ResourceHooks)) : IO CloseReport := do
  let mut failures := #[]
  for phase in #[CleanupPhase.quiesce, .drain, .release] do
    for (name, hooks) in resources.reverse do
      try
        match phase with
        | .quiesce => hooks.quiesce
        | .drain => hooks.drain
        | .release => hooks.release
      catch error => failures := failures.push ⟨name, phase, error.toString⟩
  return ⟨failures⟩

/-- Exactly one caller performs cleanup; concurrent/repeated callers join the
same completion/report. All phases continue after errors. Readiness drops first. -/
def close (scope : Scope) : IO CloseReport := do
  let (completion, owned) ← scope.state.atomically do
    let state ← get
    if let some completion := state.completion then
      return (completion, none)
    else
      let completion ← IO.Promise.new
      set { state with lifecycle := .closing, resources := #[], completion := some completion }
      return (completion, some state.resources)
  if let some resources := owned then
    let report ← clean resources
    scope.state.atomically do modify fun state => { state with lifecycle := .closed }
    completion.resolve report
    return report
  else
    IO.wait completion.result!

/-- Retain a task, request cooperative stop at quiesce, and join it at drain.
`stop` must unblock the action: `IO.cancel` does not interrupt arbitrary blocking
IO. A failed task is reported as a drain failure, never swallowed. -/
def spawn (scope : Scope) (name : String) (action stop : IO Unit) :
    IO (Task (Except IO.Error Unit)) :=
  scope.acquire name do
    let task ← IO.asTask action
    return { value := task, hooks := { quiesce := stop, drain := do
      IO.ofExcept (← IO.wait task) } }

end Scope

structure Application (α : Type) where
  value : α
  scope : Scope

def Application.close (app : Application α) : IO CloseReport := app.scope.close

/-- Roll back every registered resource on failure. The primary error and any
cleanup failures are preserved in the diagnostic. Readiness remains explicit. -/
def buildManaged (build : Scope → IO α) : IO (Application α) := do
  let scope ← Scope.new
  try
    return ⟨← build scope, scope⟩
  catch error =>
    let report ← scope.close
    if report.failures.isEmpty then throw error
    throw <| IO.userError s!"{error}; rollback failures: {repr report.failures}"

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
