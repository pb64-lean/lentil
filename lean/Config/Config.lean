module

public import Lean
public meta import Lean.Elab.Deriving.Basic

public section

/-!
# Environment-backed configuration

`EnvConfig` derives structure loaders from environment variables. Field names
are converted to `SCREAMING_SNAKE_CASE`, structure defaults are used when a
variable is absent, and independent field errors accumulate before loading
fails. This module is standalone and does not depend on Lentil.
-/

namespace EnvConfig

/-- A value or an ordered collection of independent validation errors. -/
inductive Validated (α : Type) where
  | ok (value : α)
  | errors (messages : Array String)

instance : Inhabited (Validated α) := ⟨.errors #[]⟩

namespace Validated

instance : Applicative Validated where
  pure := .ok
  map f v := match v with
    | .ok a => .ok (f a)
    | .errors es => .errors es
  seq f x := match f, x () with
    | .ok g, .ok a => .ok (g a)
    | .ok _, .errors es => .errors es
    | .errors es, .ok _ => .errors es
    | .errors e₁, .errors e₂ => .errors (e₁ ++ e₂)

def toIO : Validated α → IO α
  | .ok a => pure a
  | .errors es =>
    throw <| IO.userError <|
      "configuration error:\n" ++ String.intercalate "\n" (es.toList.map ("  • " ++ ·))

end Validated

/-- Remove leading and trailing Unicode whitespace. -/
def trimWS (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  (cs.reverse.dropWhile Char.isWhitespace).reverse.foldl (·.push ·) ""

/-- Parse one environment-variable value as `α`. -/
class EnvValue (α : Type) where
  parse : String → Except String α

instance : EnvValue String where
  parse s := .ok s

instance : EnvValue Nat where
  parse s := match (trimWS s).toNat? with
    | some n => .ok n
    | none => .error "expected a natural number"

instance : EnvValue Int where
  parse s := match (trimWS s).toInt? with
    | some n => .ok n
    | none => .error "expected an integer"

instance : EnvValue Bool where
  parse s := match (trimWS s).map Char.toLower with
    | "true" | "1" | "yes" | "on" => .ok true
    | "false" | "0" | "no" | "off" => .ok false
    | _ => .error "expected a boolean"

instance : EnvValue System.FilePath where
  parse s := .ok ⟨s⟩

/-- Comma-separated list; blank entries are dropped, so `""` gives `#[]`. -/
instance [EnvValue α] : EnvValue (Array α) where
  parse s := ((s.splitOn ",").map trimWS |>.filter (· ≠ "")).toArray.mapM EnvValue.parse

instance [EnvValue α] : EnvValue (List α) where
  parse s := return (← EnvValue.parse (α := Array α) s).toList

-- Loaders are ordinary String → IO functions. Scope reports to the calling
-- thread so nested loads, record updates, and concurrent runs stay independent.
-- A missing report means an untracked custom result, which we must preserve.
private initialize presence : IO.Ref (Std.HashMap UInt64 (Option Bool)) ← IO.mkRef {}

private def reportPresence (present : Bool) : BaseIO Unit := do
  let tid ← IO.getTID
  presence.modify (·.modify tid fun previous => some (previous.getD false || present))

/-- Read and parse `key`, returning `none` when the variable is absent. -/
def readValue [EnvValue α] (key : String) : IO (Option (Validated α)) := do
  let raw ← IO.getEnv key
  reportPresence raw.isSome
  match raw with
  | none => return none
  | some raw =>
    match EnvValue.parse (α := α) raw with
    | .ok a => return some (.ok a)
    | .error msg => return some (.errors #[s!"{key}: {msg}"])

/-- A field may validate successfully without reading any supplied variable.
Track presence separately, including when parsing or validation fails. -/
structure EnvRead (α : Type) where
  present : Bool
  result : Validated α

/-- Observe the keys a loader reads and propagate their presence to its caller. -/
def EnvRead.capture (load : IO (Validated α)) : IO (EnvRead α) := do
  let tid ← IO.getTID
  let parent ← presence.modifyGet fun states => (states[tid]?, states.insert tid none)
  let (result, present) ← tryFinally' load fun _ => do
    let found ← presence.modifyGet fun states =>
      (states[tid]?.join.getD true, states.alter tid fun _ => parent)
    reportPresence found
    return found
  return ⟨present, result⟩

private def EnvRead.report (load : IO (EnvRead α)) : IO (Validated α) := do
  let r ← load
  reportPresence r.present
  return r.result

/-- Load `α` from variables beneath a caller-supplied prefix. -/
class FromEnv (α : Type) where
  ofEnv : (pfx : String) → IO (Validated α)

/-- The default environment prefix used to load `α`. -/
class EnvPrefix (α : Type) where
  envPrefix : String

/-- Read a structure field, with optional structure-default behavior. -/
class EnvField (α : Type) where
  read : (key : String) → IO (Validated α)
  readWithDefault : (key : String) → (dflt : α) → IO (Validated α)

/-- Build a loader that reports whether any of its keys were present. -/
@[instance_reducible] def FromEnv.tracked (load : String → IO (EnvRead α)) : FromEnv α where
  ofEnv pfx := EnvRead.report (load pfx)

/-- Build a field reader that reports presence even when using a default. -/
@[instance_reducible] def EnvField.tracked
    (load : String → Option α → IO (EnvRead α)) : EnvField α where
  read key := EnvRead.report (load key none)
  readWithDefault key dflt := EnvRead.report (load key (some dflt))

/-- Read a field and propagate its presence to enclosing structures. -/
def EnvField.readTracked [EnvField α] (key : String) (dflt : Option α) : IO (EnvRead α) :=
  EnvRead.capture (dflt.elim (read key) (readWithDefault key))

/-- While deciding a nested default, observe each field separately so that an
untracked custom field still counts as present even when its siblings are absent. -/
def EnvField.readDerived [EnvField α] (key : String) (dflt : Option α) : IO (Validated α) := do
  if (← presence.get).contains (← IO.getTID) then
    return (← readTracked key dflt).result
  dflt.elim (read key) (readWithDefault key)

instance (priority := 1000) [EnvValue α] : EnvField α where
  read key := do
    match ← readValue (α := α) key with
    | some v => return v
    | none => return .errors #[s!"{key}: required variable is not set"]
  readWithDefault key dflt := do
    match ← readValue (α := α) key with
    | some v => return v
    | none => return .ok dflt

instance (priority := 1100) [EnvValue α] : EnvField (Option α) where
  read key := do
    match ← readValue (α := α) key with
    | some (.ok a) => return .ok (some a)
    | some (.errors es) => return .errors es
    | none => return .ok none
  readWithDefault key dflt := do
    match ← readValue (α := α) key with
    | some (.ok a) => return .ok (some a)
    | some (.errors es) => return .errors es
    | none => return .ok dflt

instance (priority := 900) [FromEnv α] : EnvField α where
  read key := FromEnv.ofEnv (key ++ "_")
  readWithDefault key dflt := do
    let child ← EnvRead.capture (FromEnv.ofEnv (α := α) (key ++ "_"))
    return if child.present then child.result else .ok dflt

/-- Load `α` using its `EnvPrefix`, throwing one aggregated `IO.Error`. -/
def loadConfig (α : Type) [FromEnv α] [EnvPrefix α] : IO α := do
  (← FromEnv.ofEnv (α := α) (EnvPrefix.envPrefix (α := α))).toIO

/-- Load `α` with an explicit prefix, throwing one aggregated `IO.Error`. -/
def loadConfigWith (α : Type) [FromEnv α] (pfx : String) : IO α := do
  (← FromEnv.ofEnv (α := α) pfx).toIO

/-- Load `α` using its `EnvPrefix` while returning validation errors as data. -/
def tryLoadConfig (α : Type) [FromEnv α] [EnvPrefix α] :
    IO (Except (Array String) α) := do
  match ← FromEnv.ofEnv (α := α) (EnvPrefix.envPrefix (α := α)) with
  | .ok a => return .ok a
  | .errors es => return .error es

meta section Deriving
open Lean Elab Command Term Meta PrettyPrinter

/-- Convert a Lean field name to its environment-variable segment. -/
def screamingSnake (s : String) : String := Id.run do
  let mut out := ""
  let mut prevLower := false
  for c in s.toList do
    if c.isUpper && prevLower then
      out := out.push '_'
    out := out.push c.toUpper
    prevLower := c.isLower || c.isDigit
  return out

private def mkFromEnvInstance (declName : Name) : CommandElabM Bool := do
  let env ← getEnv
  unless isStructure env declName do
    throwError "`FromEnv` can only be derived for structures; {declName} is not one"
  let some (.inductInfo info) := env.find? declName
    | throwError "{declName} is not an inductive declaration"
  unless info.numParams == 0 && info.levelParams.isEmpty do
    throwError
      "`FromEnv` does not support parameterised or universe-polymorphic structures"
  let fields := getStructureFields env declName
  for f in fields do
    if (isSubobjectField? env declName f).isSome then
      throwError
        "`FromEnv` does not support `extends`; give the parent structure its own field"
  -- `lentil_config` invokes this handler itself. If the declaration also has a
  -- redundant `deriving FromEnv`, the normal deriving pass must be harmless.
  let alreadyDefined ← liftTermElabM do
    let type := mkApp (mkConst ``FromEnv) (mkConst declName)
    try
      let _ ← synthInstance type
      pure true
    catch _ => pure false
  if alreadyDefined then return true
  let ctorName := (getStructureCtor env declName).name
  let ty := mkCIdent declName
  let ctor := mkCIdent ctorName
  -- Structure defaults live in `T.field._default`, which is elaboration-time
  -- only and has no compiled code, so it cannot be *referenced* by the instance
  -- we are about to emit. Recover the underlying term instead and splice that.
  let defaults : Array (Option Term) ← liftTermElabM do
    forallTelescopeReducing (← getConstInfo ctorName).type fun args _ => do
      let mut out := #[]
      for i in [0 : fields.size] do
        let f := fields[i]!
        match getDefaultFnForField? env declName f with
        | none => out := out.push none
        | some d =>
          let info ← getConstInfo d
          unless ← isDefEq info.type (← inferType args[i]!) do
            throwError
              "`FromEnv`: the default for field `{f}` refers to another field, \
               which cannot be resolved before that field is read"
          let some val := info.value?
            | throwError "`FromEnv`: cannot read the default value for field `{f}`"
          out := out.push (some (← withOptions (·.setBool `pp.fullNames true) <| delab val))
      return out
  let mut stmts : Array (TSyntax ``Lean.Parser.Term.doSeqItem) := #[]
  let mut vals : Array Ident := #[]
  for i in [0 : fields.size] do
    let f := fields[i]!
    let v := mkIdent (Name.mkSimple s!"__field_{f.getString!}")
    let key := Syntax.mkStrLit (screamingSnake f.getString!)
    let dflt ← match defaults[i]! with
      | some d => `(some $d)
      | none => `(none)
    stmts := stmts.push <| ← `(Lean.Parser.Term.doSeqItem|
      let $v ← EnvConfig.EnvField.readDerived (pfx ++ $key) $dflt)
    vals := vals.push v
  -- `Ctor <$> v₁ <*> v₂ <*> …`, which accumulates errors across all fields.
  let app ←
    match vals.toList with
    | [] => `(pure $ctor)
    | v :: vs => do
      let mut a ← `($ctor <$> $v)
      for w in vs do
        a ← `($a <*> $w)
      pure a
  -- The fields already reported their own lookups. An empty structure reads no keys.
  stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| return ⟨false, $app⟩))
  elabCommand <| ← `(command|
    instance : EnvConfig.FromEnv $ty :=
      EnvConfig.FromEnv.tracked fun pfx => do $[$stmts]*)
  return true

initialize
  Lean.Elab.registerDerivingHandler ``FromEnv fun declNames =>
    declNames.allM mkFromEnvInstance

end Deriving

end EnvConfig
