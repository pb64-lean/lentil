namespace Lentil

/-- A constructible value. Calling `make` directly has prototype semantics. -/
class Bean (α : Type) where
  make : IO α

@[always_inline] def ioPure (value : α) : IO α := pure value
@[always_inline] def ioBind (action : IO α) (next : α → IO β) : IO β := action >>= next
@[reducible, always_inline] def beanOfAction (action : IO α) : Bean α := ⟨action⟩

/-- Access a bean in a generated application context. -/
class Has (Γ : Type) (α : Type) where
  get : Γ → α

/-- Fetch a value from any generated context. -/
def get [Has Γ α] (ctx : Γ) : α := Has.get ctx

/-- A portable, reified description of a bean registry. -/
structure RegistrySpec where
  nodes : List (Lean.Name × List Lean.Name)
  deriving Repr, DecidableEq

end Lentil
