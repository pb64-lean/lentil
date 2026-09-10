/-! Phased cleanup commands and their execution contract. -/
namespace Lentil

inductive CleanupPhase where
  | quiesce | drain | release
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Cleanup

variable {α β γ : Type}

/-- A hook invocation indexed by its registered resource. -/
structure Action (α : Type) where
  phase : CleanupPhase
  resource : α
  deriving Repr

/-- A completed invocation; `none` denotes a successful return. -/
structure Event (α : Type) where
  action : Action α
  error : Option String
  deriving Repr

structure Result (α : Type) where
  events : List (Event α)
  releasesDeferred : Bool

/-- A finite command program, interpreted by the managed scope's IO driver. -/
inductive Program (α β : Type) where
  | done (value : β)
  | call (action : Action α) (next : Option String → Program α β)

def Program.bind (program : Program α β) (next : β → Program α γ) : Program α γ :=
  match program with
  | .done value => next value
  | .call action cont => .call action (fun error => (cont error).bind next)

/-- Accumulate completed hook outcomes in reverse order. -/
def phaseFrom (kind : CleanupPhase) : List α → List (Event α) → Program α (List (Event α))
  | [], events => .done events.reverse
  | resource :: rest, events =>
    let action := { phase := kind, resource }
    .call action fun error =>
      phaseFrom kind rest ({ action, error } :: events)

/-- Run every hook in a phase, retaining every return value and error. -/
def phase (kind : CleanupPhase) (resources : List α) : Program α (List (Event α)) :=
  phaseFrom kind resources []

def failed (events : List (Event α)) : Bool := events.any (·.error.isSome)

/-- Registration is dependency-first. Every phase traverses it in reverse.
A resumed attempt omits quiesce and repeats the entire drain barrier. -/
def program (resources : List α) (resume : Bool) : Program α (Result α) :=
  let order := resources.reverse
  let quiesce := if resume then .done [] else phase .quiesce order
  quiesce.bind fun quiet =>
    (phase .drain order).bind fun drained =>
      if failed drained then
        .done { events := quiet ++ drained, releasesDeferred := true }
      else
        (phase .release order).bind fun released =>
          .done { events := quiet ++ drained ++ released, releasesDeferred := false }

/-- Complete executions permit arbitrary hook outcomes. -/
inductive Executes : Program α β → List (Event α) → β → Prop where
  | done : Executes (.done value) [] value
  | call : Executes (next error) tail value →
      Executes (.call action next) ({ action, error } :: tail) value

/-- Keep the certified result type fixed across recursive calls. The proof
continuation composes completed invocations and is erased during compilation. -/
private def Program.interpretFrom [Monad m] (invoke : Action α → m (Option String))
    (root p : Program α β)
    (certify : ∀ value, (∃ trace, Executes p trace value) → ∃ trace, Executes root trace value) :
    m { value : β // ∃ trace, Executes root trace value } :=
  match p with
  | .done value => pure ⟨value, certify value ⟨[], .done⟩⟩
  | .call action next => do
    let error ← invoke action
    Program.interpretFrom invoke root (next error) fun value h => by
      obtain ⟨trace, hexec⟩ := h
      exact certify value ⟨{ action, error } :: trace, .call hexec⟩

/-- Interpret commands and certify the returned value using each actual hook
outcome. The handler returns after the hook completes or throws. Execution
certificates are erased and the IO traversal uses constant stack space. -/
def Program.interpret [Monad m] (invoke : Action α → m (Option String))
    (p : Program α β) : m { value : β // ∃ trace, Executes p trace value } :=
  Program.interpretFrom invoke p p (fun _ h => h)

theorem executes_done_iff : Executes (.done value : Program α β) trace result ↔
    trace = [] ∧ result = value := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done

theorem executes_bind_iff (p : Program α β) (next : β → Program α γ) :
    Executes (p.bind next) trace result ↔
      ∃ before value after, Executes p before value ∧
        Executes (next value) after result ∧ trace = before ++ after := by
  induction p generalizing trace result with
  | done value =>
    simp only [Program.bind]
    constructor
    · intro h; exact ⟨[], value, trace, .done, h, rfl⟩
    · rintro ⟨before, intermediate, after, h, ht, heq⟩
      cases h
      simpa using heq ▸ ht
  | call action cont ih =>
    constructor
    · intro h
      cases h with
      | call h =>
        obtain ⟨before, value, after, hp, hs, rfl⟩ := (ih _).mp h
        exact ⟨_ :: before, value, after, .call hp, hs, rfl⟩
    · rintro ⟨before, value, after, hp, hs, rfl⟩
      cases hp with
      | call hp =>
        exact .call ((ih _).mpr ⟨_, _, _, hp, hs, rfl⟩)

theorem phaseFrom_trace {resources : List α}
    (h : Executes (phaseFrom kind resources accumulated) trace events) :
    events = accumulated.reverse ++ trace ∧
      trace.map (·.action) = resources.map (Action.mk kind) := by
  induction resources generalizing accumulated trace events with
  | nil =>
    obtain ⟨rfl, rfl⟩ := executes_done_iff.mp h
    exact ⟨by simp, rfl⟩
  | cons resource rest ih =>
    cases h with
    | call h =>
      obtain ⟨hevents, horder⟩ := ih h
      exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hevents,
        congrArg (Action.mk kind resource :: ·) horder⟩

theorem phase_trace {resources : List α} (h : Executes (phase kind resources) trace events) :
    events = trace ∧ trace.map (·.action) = resources.map (Action.mk kind) := by
  simpa [phase] using phaseFrom_trace h

/-- Every complete attempt consists of ordered quiesce and drain phases,
followed by either the ordered release phase or a deferred-release report. -/
theorem program_trace {resources : List α} (h : Executes (program resources resume) trace result) :
    ∃ quiet drained,
      quiet.map (·.action) =
        (if resume then [] else resources.reverse.map (Action.mk .quiesce)) ∧
      drained.map (·.action) = resources.reverse.map (Action.mk .drain) ∧
      ((failed drained = true ∧ trace = quiet ++ drained ∧
          result = ⟨trace, true⟩) ∨
        (failed drained = false ∧ ∃ released,
          released.map (·.action) = resources.reverse.map (Action.mk .release) ∧
          trace = quiet ++ drained ++ released ∧ result = ⟨trace, false⟩)) := by
  obtain ⟨quiet, quietResult, afterQuiet, hq, hAfterQuiet, rfl⟩ := executes_bind_iff _ _ |>.mp h
  have hquiet : quietResult = quiet ∧ quiet.map (·.action) =
      (if resume then [] else resources.reverse.map (Action.mk .quiesce)) := by
    cases resume with
    | false => exact phase_trace hq
    | true =>
      obtain ⟨rfl, rfl⟩ := executes_done_iff.mp hq
      exact ⟨rfl, rfl⟩
  obtain ⟨hquietEq, hquiet⟩ := hquiet
  subst quietResult
  obtain ⟨drained, drainResult, afterDrain, hd, hAfterDrain, rfl⟩ :=
    executes_bind_iff _ _ |>.mp hAfterQuiet
  obtain ⟨hdrainEq, hdrained⟩ := phase_trace hd
  subst drainResult
  refine ⟨quiet, drained, hquiet, hdrained, ?_⟩
  cases hf : failed drained with
  | true =>
    simp only [hf, ↓reduceIte] at hAfterDrain
    obtain ⟨rfl, rfl⟩ := executes_done_iff.mp hAfterDrain
    exact Or.inl ⟨rfl, by simp, by simp⟩
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hAfterDrain
    obtain ⟨released, releaseResult, afterRelease, hre, hAfterRelease, rfl⟩ :=
      executes_bind_iff _ _ |>.mp hAfterDrain
    obtain ⟨rfl, rfl⟩ := executes_done_iff.mp hAfterRelease
    obtain ⟨hreleaseEq, hreleased⟩ := phase_trace hre
    subst releaseResult
    exact Or.inr ⟨rfl, released, hreleased, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩

private theorem event_phase {events : List (Event α)} {resources : List α}
    (horder : events.map (·.action) = resources.map (Action.mk kind))
    (he : event ∈ events) : event.action.phase = kind := by
  have hm : event.action ∈ resources.map (Action.mk kind) :=
    horder ▸ List.mem_map.mpr ⟨event, he, rfl⟩
  obtain ⟨resource, _, heq⟩ := List.mem_map.mp hm
  exact congrArg Action.phase heq.symm

private theorem quiet_phase {events : List (Event α)} {resources : List α} {resume : Bool}
    (horder : events.map (·.action) =
      (if resume then [] else resources.map (Action.mk .quiesce)))
    (he : event ∈ events) : event.action.phase = .quiesce := by
  cases resume with
  | false => exact event_phase horder he
  | true =>
    have hempty : events = [] := List.map_eq_nil_iff.mp horder
    simp [hempty] at he

/-- Each pending invocation is reached after a finite sequence of completed
hooks. It does not require the pending hook or the rest of the attempt to finish. -/
inductive Invokes : Program α β → List (Event α) → Action α → Prop where
  | here : Invokes (.call action next) [] action
  | step : Invokes (next error) before action →
      Invokes (.call current next) ({ action := current, error } :: before) action

private theorem exists_execution (p : Program α β) :
    ∃ trace result, Executes p trace result := by
  induction p with
  | done value => exact ⟨[], value, .done⟩
  | call action next ih =>
    obtain ⟨trace, result, h⟩ := ih none
    exact ⟨_ :: trace, result, .call h⟩

private theorem Invokes.completion {p : Program α β} (h : Invokes p before action) :
    ∃ after result, Executes p
      (before ++ { action, error := none } :: after) result := by
  induction h with
  | @here action next =>
    obtain ⟨trace, result, h⟩ := exists_execution (next none)
    exact ⟨trace, result, .call h⟩
  | step h ih =>
    obtain ⟨after, result, hh⟩ := ih
    exact ⟨after, result, .call hh⟩

private theorem split_after {first rest before after : List (Event α)}
    (hfirst : ∀ e ∈ first, e.action.phase ≠ .release)
    (he : event.action.phase = .release)
    (heq : first ++ rest = before ++ event :: after) :
    ∃ middle, before = first ++ middle := by
  induction first generalizing before with
  | nil => exact ⟨before, rfl⟩
  | cons head tail ih =>
    cases before with
    | nil =>
      have hhead : head = event := (List.cons.inj heq).1
      exact False.elim (hfirst head (by simp) (hhead ▸ he))
    | cons current before =>
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      obtain ⟨middle, rfl⟩ := ih (fun e hm => hfirst e (by simp [hm])) htail
      exact ⟨middle, rfl⟩

/-- Before any release is invoked, every registered drain has already returned
successfully in reverse registration order. This covers incomplete attempts. -/
theorem release_barrier {resources : List α}
    (h : Invokes (program resources resume) before action)
    (hrelease : action.phase = .release) :
    ∃ quiet drained earlierReleases,
      before = quiet ++ drained ++ earlierReleases ∧
      drained.map (·.action) = resources.reverse.map (Action.mk .drain) ∧
      ∀ event ∈ drained, event.error = none := by
  obtain ⟨after, result, hexec⟩ := h.completion
  obtain ⟨quiet, drained, hq, hd, cases⟩ := program_trace hexec
  have hnot : ∀ e ∈ quiet ++ drained, e.action.phase ≠ .release := by
    intro e hm
    rcases List.mem_append.mp hm with hqmem | hdmem
    · simp [quiet_phase hq hqmem]
    · simp [event_phase hd hdmem]
  rcases cases with ⟨hf, heq, _⟩ | ⟨hf, released, _, heq, _⟩
  · have hm : ({ action, error := none } : Event α) ∈ quiet ++ drained :=
      heq ▸ List.mem_append.mpr (Or.inr (by simp))
    exact False.elim (hnot _ hm hrelease)
  · obtain ⟨earlier, hearlier⟩ := split_after hnot hrelease heq.symm
    refine ⟨quiet, drained, earlier, hearlier, hd, ?_⟩
    intro event hm
    have hnone := (List.any_eq_false.mp hf) event hm
    cases hevent : event.error <;> simp_all

/-- A reported drain failure withholds every release in that attempt. -/
theorem drain_failure_defers {resources : List α}
    (h : Executes (program resources resume) trace result)
    (he : event ∈ trace) (hphase : event.action.phase = .drain)
    (herror : event.error.isSome = true) :
    result.releasesDeferred = true ∧
      ∀ e ∈ trace, e.action.phase ≠ .release := by
  obtain ⟨quiet, drained, hq, hd, cases⟩ := program_trace h
  rcases cases with ⟨_, rfl, rfl⟩ | ⟨hf, released, hr, rfl, _⟩
  · refine ⟨rfl, ?_⟩
    intro e hm
    rcases List.mem_append.mp hm with hqmem | hdmem
    · simp [quiet_phase hq hqmem]
    · simp [event_phase hd hdmem]
  · have hmem : event ∈ drained := by
      rcases List.mem_append.mp he with hqd | hrmem
      · rcases List.mem_append.mp hqd with hqmem | hdmem
        · have := quiet_phase hq hqmem; simp [hphase] at this
        · exact hdmem
      · have := event_phase hr hrmem; simp [hphase] at this
    have hn := (List.any_eq_false.mp hf) event hmem
    simp [herror] at hn

/-- A completed drain error prevents a later release invocation even while the
attempt is still running. -/
theorem drain_failure_blocks_release {resources : List α}
    (h : Invokes (program resources resume) before action)
    (he : event ∈ before) (hphase : event.action.phase = .drain)
    (herror : event.error.isSome = true) : action.phase ≠ .release := by
  obtain ⟨after, result, hexec⟩ := h.completion
  have herr := drain_failure_defers hexec
    (List.mem_append.mpr (Or.inl he)) hphase herror
  exact herr.2 { action, error := none } (by simp)

/-- Resumed attempts invoke no quiesce hooks. -/
theorem resume_skips_quiesce {resources : List α}
    (h : Invokes (program resources true) before action) :
    action.phase ≠ .quiesce := by
  obtain ⟨after, result, hexec⟩ := h.completion
  obtain ⟨quiet, drained, hq, hd, cases⟩ := program_trace hexec
  have hquiet : quiet = [] := List.map_eq_nil_iff.mp hq
  subst quiet
  have hm : ({ action, error := none } : Event α) ∈
      before ++ { action, error := none } :: after := by simp
  rcases cases with ⟨_, heq, _⟩ | ⟨_, released, hr, heq, _⟩
  · rw [heq] at hm
    have hp : action.phase = .drain := event_phase hd (by simpa using hm)
    simp [hp]
  · rw [heq] at hm
    rcases List.mem_append.mp hm with hdmem | hrmem
    · have hp : action.phase = .drain := event_phase hd (by simpa using hdmem)
      simp [hp]
    · have hp : action.phase = .release := event_phase hr hrmem
      simp [hp]

/-- Resources invoked in one phase, preserving invocation order. -/
def resourcesIn (kind : CleanupPhase) (trace : List (Event α)) : List α :=
  (trace.map (·.action)).filterMap fun action =>
    if action.phase = kind then some action.resource else none

/-- Once drainage succeeds, every release is attempted in reverse registration
order, including when other release hooks return errors. -/
theorem release_order {resources : List α}
    (h : Executes (program resources resume) trace result)
    (hfinished : result.releasesDeferred = false) :
    resourcesIn .release trace = resources.reverse := by
  obtain ⟨quiet, drained, hq, hd, cases⟩ := program_trace h
  rcases cases with ⟨_, _, rfl⟩ | ⟨_, released, hr, rfl, _⟩
  · contradiction
  · simp only [resourcesIn, List.map_append, List.filterMap_append, hq, hd, hr]
    have filterNone (xs : List α) : xs.filterMap (fun _ => (none : Option α)) = [] := by
      induction xs <;> simp_all
    cases resume <;> simp [List.filterMap_map, Function.comp_def, filterNone]

/-- Dependency-first registration gives dependent-first release. -/
theorem dependent_before_dependency {resources : List α}
    (h : Executes (program resources resume) trace result)
    (hfinished : result.releasesDeferred = false)
    (hregistered : resources = first ++ dependency :: middle ++ dependent :: last) :
    resourcesIn .release trace =
      last.reverse ++ dependent :: (middle.reverse ++ dependency :: first.reverse) := by
  rw [release_order h hfinished, hregistered]
  simp [List.reverse_append, List.reverse_cons, List.append_assoc]

end Cleanup
end Lentil
