import Lean
import Lentil.Core

open Lean Elab Command Meta

namespace Lentil

/-- Compile-time metadata persisted through module imports. -/
structure BeanInfo where
  decl : Name
  inst : Name
  provides : Expr
  deps : Array Expr
  depNames : Array Name
  effectful : Bool
  priority : Nat
  component : Bool
  deriving Inhabited

initialize beanExt : SimplePersistentEnvExtension BeanInfo (Array BeanInfo) ←
  registerSimplePersistentEnvExtension {
    name := `Lentil.beanExt
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.flatten
  }

private def ioType (α : Expr) : Expr := mkApp (mkConst ``IO) α
private def beanType (α : Expr) : Expr := mkApp (mkConst ``Bean) α

private def mkPureIO (α value : Expr) : MetaM Expr := do
  pure <| mkApp2 (mkConst ``ioPure) α value

private def mkBindIO (α β action : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  withLocalDecl `value .default α fun value => do
    let body ← k value
    let fn ← mkLambdaFVars #[value] body
    pure <| mkAppN (mkConst ``ioBind) #[α, β, action, fn]

private partial def attrAtoms (stx : Syntax) : List String :=
  if stx.isAtom then [stx.getAtomVal] else stx.getArgs.toList.flatMap attrAtoms

private def parsePriority (stx : Syntax) : Nat :=
  let atoms := attrAtoms stx
  if atoms.contains "high" then 2000
  else
    (atoms.findSome? fun s => s.toNat?).getD 1000

private structure Recipe where
  decl : Name
  provides : Expr
  deps : Array Expr
  depNames : Array Name
  passThrough : Array (Name × BinderInfo × Expr)
  effectful : Bool
  component : Bool

private def unwrapIO (ty : Expr) : Bool × Expr :=
  match ty.getAppFnArgs with
  | (``IO, #[α]) => (true, α)
  | _ => (false, ty)

private def analyzeDef (decl : Name) : MetaM Recipe := do
  let ci ← getConstInfo decl
  unless ci.levelParams.isEmpty do
    throwError "[lentil] universe-polymorphic recipes are not supported in v1"
  let mut ty := ci.type
  let mut deps := #[]
  let mut depNames := #[]
  let mut pass := #[]
  while ty.isForall do
    let .forallE n domain body bi := ty | unreachable!
    if bi == .instImplicit then
      pass := pass.push (n, bi, domain)
      ty := body.instantiate1 (mkBVar 0)
    else if bi == .default && !n.isAnonymous then
      unless !domain.hasLooseBVars && !domain.hasFVar && !domain.hasMVar do
        throwError "[lentil] dependency types must be closed"
      deps := deps.push domain
      depNames := depNames.push n
      ty := body.instantiate1 (mkBVar 0)
    else
      break
  let (effectful, provides) := unwrapIO ty
  unless !provides.hasLooseBVars && !provides.hasFVar && !provides.hasMVar do
    throwError "[lentil] provided types must be closed and monomorphic"
  unless (← inferType provides).isSort do throwError "[lentil] a bean must provide a type"
  pure { decl, provides, deps, depNames, passThrough := pass, effectful, component := false }

private def analyzeStructure (decl : Name) : MetaM Recipe := do
  let env ← getEnv
  let some _ := getStructureInfo? env decl
    | throwError "[lentil] `{decl}` is not a structure"
  let iv ← getConstInfoInduct decl
  unless iv.levelParams.isEmpty && iv.numParams == 0 do
    throwError "[lentil] parameterized structures are not supported in v1"
  let fields := getStructureFields env decl
  let mut deps := #[]
  let mut names := #[]
  for field in fields do
    if (getDefaultFnForField? env decl field).isNone then
      let fi ← getConstInfo field
      let fieldTy := fi.type.bindingBody!
      deps := deps.push fieldTy
      names := names.push field.getString!
  pure {
    decl := iv.ctors[0]!
    provides := mkConst decl
    deps
    depNames := names.map Name.mkSimple
    passThrough := #[]
    effectful := false
    component := true
  }

private def analyzeRecipe (decl : Name) : MetaM Recipe := do
  if isStructure (← getEnv) decl then analyzeStructure decl else analyzeDef decl

private def mkRecipeValue (r : Recipe) (pass depValues : Array Expr) : MetaM Expr := do
  if r.component then
    let env ← getEnv
    let structName := r.provides.constName!
    let fields := getStructureFields env structName
    let mut values := #[]
    let mut depIdx := 0
    for field in fields do
      if let some defaultFn := getDefaultFnForField? env structName field then
        values := values.push (mkConst defaultFn)
      else
        values := values.push depValues[depIdx]!
        depIdx := depIdx + 1
    pure <| mkAppN (mkConst r.decl) values
  else
    pure <| mkAppN (mkConst r.decl) (pass ++ depValues)

private def generateInstance (r : Recipe) (prio : Nat) : MetaM Name := do
  let instName := `Lentil |>.append (.str .anonymous s!"instBean_{r.decl.toString.replace "." "_"}")
  let rec addPass (i : Nat) (passVals : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
    if h : i < r.passThrough.size then
      let (n, bi, ty) := r.passThrough[i]
      withLocalDecl n bi ty fun fv =>
        withNewLocalInstance ty.getAppFn.constName! fv <| addPass (i + 1) (passVals.push fv) k
    else k passVals
  let _ ← addPass 0 #[] fun passVals => do
    let rec addDeps (i : Nat) (insts : Array Expr) (k : Array Expr → MetaM Expr) : MetaM Expr := do
      if h : i < r.deps.size then
        let ty := beanType r.deps[i]
        withLocalDecl (r.depNames[i]!.appendAfter "Bean") .instImplicit ty fun fv =>
          withNewLocalInstance ``Bean fv <| addDeps (i + 1) (insts.push fv) k
      else k insts
    addDeps 0 #[] fun depInsts => do
      let rec sequence (i : Nat) (vals : Array Expr) : MetaM Expr := do
        if h : i < r.deps.size then
          let action := mkApp2 (mkConst ``Bean.make) r.deps[i] depInsts[i]!
          mkBindIO r.deps[i] r.provides action fun value => sequence (i + 1) (vals.push value)
        else
          let value ← mkRecipeValue r passVals vals
          if r.effectful then pure value else mkPureIO r.provides value
      let action ← sequence 0 #[]
      let beanValue := mkApp2 (mkConst ``beanOfAction) r.provides action
      let value ← mkLambdaFVars (passVals ++ depInsts) beanValue
      let type ← mkForallFVars (passVals ++ depInsts) (beanType r.provides)
      addDecl <| .defnDecl {
        name := instName, levelParams := [], type, value
        hints := .regular 0, safety := .safe
      }
      registerInstance instName .global prio
      pure beanValue
  pure instName

initialize registerBuiltinAttribute {
  name := `lentil
  descr := "register a definition or structure as a Lentil bean"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "[lentil] only global registration is supported"
    let prio := parsePriority stx
    let info ← MetaM.run' do
      let recipe ← analyzeRecipe decl
      let inst ← generateInstance recipe prio
      let info : BeanInfo := {
        decl := recipe.decl, inst, provides := recipe.provides,
        deps := recipe.deps, depNames := recipe.depNames,
        effectful := recipe.effectful, priority := prio, component := recipe.component
      }
      pure info
    modifyEnv fun env => beanExt.addEntry env info
}

private def sameType (a b : Expr) : MetaM Bool := isDefEq a b

private def providersFor (infos : Array BeanInfo) (ty : Expr) : MetaM (Array BeanInfo) := do
  infos.filterM fun i => sameType i.provides ty

private def selectProvider (infos : Array BeanInfo) (ty : Expr) : MetaM (Option BeanInfo) := do
  let candidates ← providersFor infos ty
  if candidates.isEmpty then return none
  let maxPrio := candidates.foldl (fun n i => max n i.priority) 0
  let winners := candidates.filter (·.priority == maxPrio)
  if winners.size != 1 then
    throwError "[lentil] ambiguous bean for {ty}: {winners.map (·.decl)} all have priority {maxPrio}"
  pure winners[0]?

private partial def validateType (infos : Array BeanInfo) (ty : Expr)
    (path : Array Expr := #[]) : MetaM Unit := do
  if ← path.anyM (sameType ty) then
    throwError "[lentil] dependency cycle while resolving {ty}"
  if let some info ← selectProvider infos ty then
    for dep in info.deps do validateType infos dep (path.push ty)
  else
    let goal := beanType ty
    try let _ ← synthInstance goal
    catch _ => throwError "[lentil] no bean provides {ty}; add `@[lentil]` or import its module"

private def validateAll : CommandElabM Unit := liftTermElabM do
  let infos := beanExt.getState (← getEnv)
  for info in infos do validateType infos info.provides

syntax (name := validateBeansCmd) "validate_beans" : command
elab_rules : command
  | `(validate_beans) => validateAll

private def lowerFirst (s : String) : String :=
  match s.toList with | [] => "bean" | c :: cs => (String.singleton c.toLower) ++ String.ofList cs

private def fieldBase (info : BeanInfo) : Name :=
  Name.mkSimple <| if info.component then lowerFirst info.provides.constName!.getString! else info.decl.getString!

private def uniqueFieldNames (infos : Array BeanInfo) : Array Name := Id.run do
  let mut used : Std.HashMap Name Nat := {}
  let mut out := #[]
  for info in infos do
    let base := fieldBase info
    let count := used.getD base 0
    used := used.insert base (count + 1)
    out := out.push <| if count == 0 then base else base.appendAfter s!"_{count + 1}"
  return out

syntax (name := makeContextCmd) "make_context" ident : command

elab "make_context" ctx:ident : command => do
      validateAll
      let infos := beanExt.getState (← getEnv)
      let selected ← liftTermElabM <| infos.filterM fun info => do
        return (← selectProvider infos info.provides).any (·.inst == info.inst)
      let fields := uniqueFieldNames selected
      let types ← liftTermElabM <| selected.mapM fun i => PrettyPrinter.delab i.provides
      let fieldIds := fields.map mkIdent
      elabCommand (← `(structure $ctx where $[$fieldIds:ident : $types:term]* ))
      let ctxName ← liftCoreM <| resolveGlobalConstNoOverload ctx
      let mut apps : Array Term := #[]
      for h : i in *...selected.size do
        let info := selected[i]
        let mut depTerms : Array Term := #[]
        for dep in info.deps do
          let j? ← liftTermElabM <| selected.findIdxM? fun p => sameType p.provides dep
          let j := j?.getD selected.size
          unless j < fieldIds.size do throwError "[lentil] internal dependency planning error"
          depTerms := depTerms.push fieldIds[j]!
        if info.component then
          let names := info.depNames.map mkIdent
          apps := apps.push (← `({ $[$names:ident := $depTerms:term],* }))
        else
          let recipe := mkCIdent info.decl
          apps := apps.push (← `($recipe:ident $depTerms:term*))
      let valueIds := fields.map mkIdent
      let mut body : Term ← `(pure ({ $[$fieldIds:ident := $valueIds:ident],* } : $ctx))
      for i in List.range selected.size |>.reverse do
        let id := fieldIds[i]!
        let app := apps[i]!
        let ty := types[i]!
        if selected[i]!.effectful then body ← `(do let $id:ident : $ty ← $app:term; $body:term)
        else body ← `(do let $id:ident : $ty := $app:term; $body:term)
      let buildName := mkIdent (ctxName ++ `build)
      elabCommand (← `(def $buildName : IO $ctx := $body))
      for h : i in *...selected.size do
        let ty := types[i]!
        let accessor := mkIdent (ctxName ++ fields[i]!)
        elabCommand (← `(instance : Has $ctx $ty := ⟨$accessor⟩))

syntax (name := wireTerm) "wire" term : term

private partial def collectPlan (infos : Array BeanInfo) (ty : Expr)
    (out : Array BeanInfo := #[]) (path : Array Expr := #[]) : MetaM (Array BeanInfo) := do
  if ← out.anyM fun i => sameType i.provides ty then return out
  if ← path.anyM (sameType ty) then throwError "[lentil] dependency cycle while wiring {ty}"
  let some info ← selectProvider infos ty
    | throwError "[lentil] `wire` requires a registered bean for {ty}"
  let mut result := out
  for dep in info.deps do result ← collectPlan infos dep result (path.push ty)
  pure <| result.push info

elab "wire" tyStx:term : term => do
  let ty ← Term.elabType tyStx
  let infos := beanExt.getState (← getEnv)
  validateType infos ty
  let plan ← collectPlan infos ty
  let names := uniqueFieldNames plan
  let ids := names.map mkIdent
  let types ← plan.mapM fun i => PrettyPrinter.delab i.provides
  let mut apps : Array Term := #[]
  for h : i in *...plan.size do
    let info := plan[i]
    let mut depTerms : Array Term := #[]
    for dep in info.deps do
      let j? ← plan.findIdxM? fun p => sameType p.provides dep
      let j := j?.getD plan.size
      unless j < ids.size do throwError "[lentil] internal wire planning error"
      depTerms := depTerms.push ids[j]!
    if info.component then
      let depIds := info.depNames.map mkIdent
      apps := apps.push (← `({ $[$depIds:ident := $depTerms:term],* }))
    else
      let recipe := mkCIdent info.decl
      apps := apps.push (← `($recipe:ident $depTerms:term*))
  let root := ids[ids.size - 1]!
  let mut body : Term ← `(pure $root)
  for i in List.range plan.size |>.reverse do
    let id := ids[i]!
    let app := apps[i]!
    let typeStx := types[i]!
    if plan[i]!.effectful then body ← `(do let $id:ident : $typeStx ← $app:term; $body:term)
    else body ← `(do let $id:ident : $typeStx := $app:term; $body:term)
  Term.elabTerm body (some <| ioType ty)

syntax (name := beanGraphCmd) "#bean_graph" : command
elab_rules : command
  | `(#bean_graph) => do
      let infos := beanExt.getState (← getEnv)
      logInfo m!"flowchart TD"
      for info in infos do
        if info.deps.isEmpty then logInfo m!"  {info.decl}"
        for dep in info.deps do logInfo m!"  {dep} --> {info.decl}"

end Lentil
