import Lean
import Config.Config
import Lentil.Core
import Lentil.Managed

open Lean Elab Command Meta

namespace Lentil

/-- Register a definition or structure as a Lentil bean. -/
syntax (name := lentil) "lentil" (ppSpace prio)? : attr

/-- Register an acquired resource; only managed composition may construct it. -/
syntax (name := lentil_managed) "lentil_managed" (ppSpace prio)? : attr

/--
Load a monomorphic structure from environment variables and register it as an
effectful Lentil bean. The prefix is literal; include separators such as the
customary trailing underscore in the string.
-/
syntax (name := lentil_config) "lentil_config" ppSpace str
  (ppSpace prio)? : attr

private def lowerFirst (s : String) : String :=
  match s.toList with
  | [] => "bean"
  | c :: cs => (String.singleton c.toLower) ++ String.ofList cs

private inductive BeanKind where
  | factory
  | component
  | configuration (envPrefix : String)
  deriving Inhabited

private def BeanKind.isComponent : BeanKind → Bool
  | .component => true
  | _ => false

private structure BeanInfo where
  source : Name
  recipe : Name
  inst : Name
  kind : BeanKind
  provides : Expr
  deps : Array Expr
  depNames : Array Name
  effectful : Bool
  managed : Bool := false
  priority : Nat
  deriving Inhabited

private initialize beanExt : SimplePersistentEnvExtension BeanInfo (Array BeanInfo) ←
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

private def parsePriority (stx : Syntax) : AttrM Nat := do
  let `(attr| lentil $[$priority?]?) := stx
    | throwError "[lentil] expected an optional priority"
  match priority? with
  | some priority => Lean.liftCommandElabM <| Lean.Elab.liftMacroM <| evalPrio priority
  | none => pure (eval_prio default)

private def parseConfigArgs (stx : Syntax) : AttrM (String × Nat) := do
  let `(attr| lentil_config $envPrefix:str $[$priority?]?) := stx
    | throwError "[lentil_config] expected a prefix string and optional priority"
  let priority ← match priority? with
    | some priority => Lean.liftCommandElabM <| Lean.Elab.liftMacroM <| evalPrio priority
    | none => pure (eval_prio default)
  pure (envPrefix.getString, priority)

private structure Recipe where
  decl : Name
  provides : Expr
  deps : Array Expr
  depNames : Array Name
  passThrough : Array Nat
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
      pass := pass.push (deps.size + pass.size)
    else if bi == .default && !n.isAnonymous then
      unless !domain.hasLooseBVars && !domain.hasFVar && !domain.hasMVar do
        throwError "[lentil] dependency types must be closed"
      deps := deps.push domain
      depNames := depNames.push n
    else
      break
    ty := body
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
    if (getEffectiveDefaultFnForField? env decl field).isNone then
      let some projection := getProjFnForField? env decl field
        | throwError "[lentil] cannot resolve structure field `{decl}.{field}`"
      let .forallE _ _ fieldTy _ := (← getConstInfo projection).type
        | throwError "[lentil] invalid projection type for structure field `{decl}.{field}`"
      unless !fieldTy.hasLooseBVars && !fieldTy.hasFVar && !fieldTy.hasMVar do
        throwError "[lentil] dependency types must be closed"
      deps := deps.push fieldTy
      names := names.push field
  pure {
    decl := iv.ctors[0]!
    provides := mkConst decl
    deps
    depNames := names
    passThrough := #[]
    effectful := false
    component := true
  }

private def analyzeRecipe (decl : Name) : MetaM Recipe := do
  if isStructure (← getEnv) decl then analyzeStructure decl else analyzeDef decl

private def mkComponentValue (r : Recipe) (depValues : Array Expr) : MetaM Expr := do
  let env ← getEnv
  let structName := r.provides.constName!
  let fields := getStructureFields env structName
  let mut values : Std.HashMap Name Expr := {}
  for field in r.depNames, value in depValues do
    values := values.insert field value
  -- Diamond inheritance can put a default before its dependencies in the
  -- constructor. Lean requests each parameter by name as it instantiates a default.
  let mut pending := fields.filterMap fun field =>
    (getEffectiveDefaultFnForField? env structName field).map (field, ·)
  while !pending.isEmpty do
    let mut deferred := #[]
    for (field, defaultFn) in pending do
      let value? ← instantiateStructDefaultValueFn? defaultFn none #[] fun name => do
        if let some value := values[name]? then return some value
        for subobject in fields do
          let some parent := isSubobjectField? env structName subobject | continue
          if (findField? env parent name).isSome then
            let some value := values[subobject]? | return none
            return some (← mkProjection value name)
        return none
      if let some (_, value) := value? then
        values := values.insert field value
      else
        deferred := deferred.push (field, defaultFn)
    if deferred.size == pending.size then
      throwError "[lentil] could not resolve defaults for fields {deferred.map Prod.fst} of `{structName}`"
    pending := deferred
  pure <| mkAppN (mkConst r.decl) (fields.map fun field => values[field]!)

private def mkRecipeValue (r : Recipe) (pass depValues : Array Expr) : MetaM Expr := do
  if r.component then
    mkComponentValue r depValues
  else
    -- Reinsert instances from left to right at their original binder positions.
    let mut args := depValues
    for position in r.passThrough, value in pass do
      args := args.insertIdx! position value
    pure <| mkAppN (mkConst r.decl) args

private def generatedName (stem : String) (decl : Name) : Name :=
  `Lentil ++ decl.appendBefore s!"{stem}_"

private def generateInstance (origin : Name) (r : Recipe) (prio : Nat)
    (compileInstance := false) : MetaM Name := do
  let instName := generatedName "instBean" origin
  -- Open the original telescope so instances can refer to earlier instances,
  -- even when explicit dependencies occur between them.
  let _ ← forallTelescope (← getConstInfo r.decl).type fun params _ => do
    let passVals := r.passThrough.map fun position => params[position]!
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
      if type.hasFVar then
        throwError "[lentil] instance parameters cannot depend on injected values"
      let declaration : Declaration := .defnDecl {
        name := instName, levelParams := [], type, value
        hints := .regular 0, safety := .safe
      }
      if compileInstance then addAndCompile declaration else addDecl declaration
      registerInstance instName .global prio
      pure beanValue
  pure instName

private def registerRecipe (source : Name) (r : Recipe) (kind : BeanKind) (prio : Nat)
    (compileInstance := false) : MetaM BeanInfo := do
  let inst ← generateInstance source r prio compileInstance
  pure {
    source, recipe := r.decl, inst, kind, provides := r.provides,
    deps := r.deps, depNames := r.depNames,
    effectful := r.effectful, priority := prio
  }

private def ensureUnregistered (source : Name) : CoreM Unit := do
  let infos := beanExt.getState (← getEnv)
  if infos.any (·.source == source) then
    throwError "[lentil] `{source}` is already registered; use exactly one of `@[lentil]` and `@[lentil_config \"...\"]`"

initialize registerBuiltinAttribute {
  name := `lentil
  descr := "register a definition or structure as a Lentil bean"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "[lentil] only global registration is supported"
    ensureUnregistered decl
    let prio ← parsePriority stx
    let info ← MetaM.run' do
      let recipe ← analyzeRecipe decl
      let kind := if recipe.component then BeanKind.component else BeanKind.factory
      registerRecipe decl recipe kind prio true
    modifyEnv fun env => beanExt.addEntry env info
}

initialize registerBuiltinAttribute {
  name := `lentil_managed
  descr := "register a resource-producing definition for managed composition"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    unless kind == .global do throwError "[lentil_managed] only global registration is supported"
    ensureUnregistered decl
    let `(attr| lentil_managed $[$priority?]?) := stx
      | throwError "[lentil_managed] expected an optional priority"
    let prio ← match priority? with
      | some priority => Lean.liftCommandElabM <| Lean.Elab.liftMacroM <| evalPrio priority
      | none => pure (eval_prio default)
    let info ← MetaM.run' do
      let recipe ← analyzeDef decl
      unless recipe.effectful do
        throwError "[lentil_managed] expected IO (Lentil.Resource T)"
      let (``Lentil.Resource, #[provides]) := recipe.provides.getAppFnArgs
        | throwError "[lentil_managed] expected IO (Lentil.Resource T)"
      -- Deliberately no Bean instance: a prototype action cannot transfer its
      -- cleanup obligations to an owner. Managed plans call the recipe directly.
      pure ({
        source := decl, recipe := decl, inst := generatedName "managed" decl,
        kind := .factory, provides, deps := recipe.deps, depNames := recipe.depNames,
        effectful := true, managed := true, priority := prio } : BeanInfo)
    modifyEnv fun env => beanExt.addEntry env info
}

private def generateEnvPrefixInstance (decl : Name) (ty : Expr) (envPrefix : String) : MetaM Name := do
  let instName := generatedName "instEnvPrefix" decl
  let instType := mkApp (mkConst ``EnvConfig.EnvPrefix) ty
  let value := mkApp2 (mkConst ``EnvConfig.EnvPrefix.mk) ty (toExpr envPrefix)
  addAndCompile <| .defnDecl {
    name := instName, levelParams := [], type := instType, value
    hints := .regular 0, safety := .safe
  }
  registerInstance instName .global 1000
  pure instName

private def generateConfigFactory (decl : Name) (ty fromEnv : Expr)
    (envPrefix : String) : MetaM Name := do
  let factoryName := generatedName "configBean" decl
  let value := mkAppN (mkConst ``EnvConfig.loadConfigWith) #[ty, fromEnv, toExpr envPrefix]
  addAndCompile <| .defnDecl {
    name := factoryName, levelParams := [], type := ioType ty, value
    hints := .regular 0, safety := .safe
  }
  pure factoryName

initialize registerBuiltinAttribute {
  name := `lentil_config
  descr := "load a structure from environment variables and register it as a Lentil bean"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "[lentil_config] only global registration is supported"
    ensureUnregistered decl
    let (envPrefix, prio) ← parseConfigArgs stx
    MetaM.run' do
      let env ← getEnv
      unless isStructure env decl do
        throwError "[lentil_config] `{decl}` must be a structure"
      let iv ← getConstInfoInduct decl
      unless iv.levelParams.isEmpty && iv.numParams == 0 do
        throwError "[lentil_config] parameterized structures are not supported"
      for field in getStructureFields env decl do
        if (isSubobjectField? env decl field).isSome then
          throwError "[lentil_config] structures using `extends` are not supported"
    Lean.liftCommandElabM <|
      Lean.Elab.applyDerivingHandlers ``EnvConfig.FromEnv #[decl]
    let info ← MetaM.run' do
      let ty := mkConst decl
      let fromEnvType := mkApp (mkConst ``EnvConfig.FromEnv) ty
      let fromEnv ← synthInstance fromEnvType
      let envPrefixType := mkApp (mkConst ``EnvConfig.EnvPrefix) ty
      let hasEnvPrefix ← try
        let _ ← synthInstance envPrefixType
        pure true
      catch _ => pure false
      if hasEnvPrefix then
        throwError "[lentil_config] `EnvConfig.EnvPrefix {decl}` is already defined; keep the prefix only in `@[lentil_config \"...\"]`"
      let _ ← generateEnvPrefixInstance decl ty envPrefix
      let factory ← generateConfigFactory decl ty fromEnv envPrefix
      let recipe : Recipe := {
        decl := factory, provides := ty, deps := #[], depNames := #[],
        passThrough := #[], effectful := true, component := false
      }
      registerRecipe decl recipe (.configuration envPrefix) prio true
    modifyEnv fun env => beanExt.addEntry env info
}

private def sameType (a b : Expr) : MetaM Bool := isDefEq a b

private def providersFor (infos : Array BeanInfo) (ty : Expr) : MetaM (Array BeanInfo) := do
  infos.filterM fun i => sameType i.provides ty

private def selectProvider (infos : Array BeanInfo) (ty : Expr) : MetaM BeanInfo := do
  let candidates ← providersFor infos ty
  if candidates.isEmpty then
    throwError "[lentil] no registered bean provides {ty}; add `@[lentil]` or import its module"
  let maxPrio := candidates.foldl (fun n i => max n i.priority) 0
  let winners := candidates.filter (·.priority == maxPrio)
  if winners.size != 1 then
    throwError "[lentil] ambiguous bean for {ty}: {winners.map (·.source)} all have priority {maxPrio}"
  pure winners[0]!

private structure Plan where
  ordered : Array BeanInfo := #[]
  completed : NameSet := {}

-- The same factory can be registered independently as ordinary and managed
-- by two imports. Their provider identifiers differ even when their sources agree.
private partial def visitProvider (infos : Array BeanInfo) (info : BeanInfo)
    (plan : Plan) (active : NameSet := {}) : MetaM Plan := do
  if plan.completed.contains info.inst then return plan
  if active.contains info.inst then
    throwError "[lentil] dependency cycle while resolving {info.provides}"
  let active := active.insert info.inst
  let mut plan := plan
  for dep in info.deps do
    plan ← visitProvider infos (← selectProvider infos dep) plan active
  return { ordered := plan.ordered.push info, completed := plan.completed.insert info.inst }

private def planAll : CommandElabM (Array BeanInfo) := liftTermElabM do
  let infos := beanExt.getState (← getEnv)
  let mut plan : Plan := {}
  for info in infos do
    if (← selectProvider infos info.provides).inst == info.inst then
      plan ← visitProvider infos info plan
  return plan.ordered

/-- Validate every registered recipe visible at this composition root. -/
syntax (name := validateBeansCmd) "validate_beans" : command
elab_rules : command
  | `(validate_beans) => discard planAll

private def shortName (name : Name) : String :=
  match name.eraseMacroScopes with
  | .str _ s => s
  | _ => "bean"

private def fieldBase (info : BeanInfo) : Name :=
  Name.mkSimple <| match info.kind with
    | .factory => shortName info.source
    | .component | .configuration _ => lowerFirst (shortName info.source)

private def uniqueFieldNames (infos : Array BeanInfo) (reserved : NameSet) : Array Name := Id.run do
  let bases := infos.map fieldBase
  let natural := NameSet.ofList bases.toList
  let mut used := reserved
  let mut out := #[]
  for base in bases do
    let mut field := base
    let mut suffix := 2
    -- A generated suffix must not take a later provider's own name.
    while used.contains field || (field != base && natural.contains field) do
      field := base.appendIndexAfter suffix
      suffix := suffix + 1
    used := used.insert field
    out := out.push field
  return out

private def reservedFields (ctx : Ident) (managed : Bool) : NameSet :=
  -- Builders and declarations Lean generates for the context structure.
  let ctxName := Name.mkSimple (shortName ctx.getId)
  let names := NameSet.ofList [ctxName, `build, `mk, `rec, `recOn, `casesOn, `noConfusion,
    `noConfusionType, `ctorIdx, `_sizeOf_1, `_sizeOf_inst]
  if managed then names.insert `tryBuild else names

-- Fresh scopes avoid capturing names. Lean treats binders starting with "__"
-- as implementation details, so class-valued beans do not become local instances.
private def valueIdsFor (plan : Array BeanInfo) : CoreM (Array Ident) :=
  plan.mapM fun _ => return mkIdent (← mkFreshUserName `__bean)

-- Context declarations are elaborated separately. Reuse the registered type
-- so earlier fields cannot supply new instances for its implicit arguments.
local syntax "provided_type% " ident : term

elab_rules : term
  | `(provided_type% $inst:ident) => do
    let some info := (beanExt.getState (← getEnv)).find? (·.inst == inst.getId)
      | throwError "[lentil] unknown bean `{inst}`"
    return info.provides

/-- Generate a singleton-sharing context structure and its `build` action. -/
syntax (name := makeContextCmd) "make_context" ident : command

/-- Generate a context whose build returns an owned Application.
Every provider returning a `Resource α` must supply independent ownership.
Rollback cleans both ordinary and managed resources. A successful build
transfers ordinary resources to the caller and keeps managed resources in
the application. To share a handle, register it once as managed and inject
its value `α`, or share the same `ResourceHooks.once` guards across providers.
Never return the same unguarded handle from two providers. -/
syntax (name := makeManagedContextCmd) "make_managed_context" ident : command

private def elaborateContext (ctx : Ident) (managed : Bool) : CommandElabM Unit := do
      -- A quoted declaration name may already refer to a global constant.
      -- Drop that resolution while keeping the macro scopes of the new name.
      let ctx := mkIdentFrom ctx ctx.getId
      let selected ← planAll
      let fields := uniqueFieldNames selected (reservedFields ctx managed)
      if !managed && selected.any (·.managed) then
        throwError "[lentil] managed resources require make_managed_context"
      let types ← selected.mapM fun info => `(provided_type% $(mkIdent info.inst))
      let fieldIds := fields.map mkIdent
      elabCommand (← `(structure $ctx where $[$fieldIds:ident : $types:term]* ))
      let ctxName ← liftCoreM <| resolveGlobalConstNoOverload ctx
      let valueIds ← liftCoreM <| valueIdsFor selected
      let mut apps : Array Term := #[]
      for h : i in *...selected.size do
        let info := selected[i]
        let mut depTerms : Array Term := #[]
        for dep in info.deps do
          let j? ← liftTermElabM <| selected.findIdxM? fun p => sameType p.provides dep
          let j := j?.getD selected.size
          unless j < valueIds.size do throwError "[lentil] internal dependency planning error"
          depTerms := depTerms.push valueIds[j]!
        if info.kind.isComponent then
          let names := info.depNames.map mkIdent
          apps := apps.push (← `({ $[$names:ident := $depTerms:term],* }))
        else
          let recipe := mkCIdent info.recipe
          apps := apps.push (← `($recipe:ident $depTerms:term*))
      let scopeId := mkIdent (← liftCoreM <| mkFreshUserName `scope)
      let mut body : Term ← `(pure ({ $[$fieldIds:ident := $valueIds:ident],* } : $ctx))
      for i in List.range selected.size |>.reverse do
        let id := valueIds[i]!
        let app := apps[i]!
        let ty := types[i]!
        let info := selected[i]!
        if info.managed || (managed && (← liftTermElabM <| whnf info.provides).isAppOf ``Resource) then
          let acquire ← if info.managed then `(Scope.acquire) else `(Scope.Internal.acquireForRollback)
          let label := Syntax.mkStrLit info.source.toString
          let action ← if info.effectful then pure app else `(pure $app)
          body ← `(do let $id:ident : $ty ← $acquire:term $scopeId $label $action
                      $body:term)
        else if info.effectful then body ← `(do let $id:ident : $ty ← $app:term; $body:term)
        else body ← `(do let $id:ident : $ty := $app:term; $body:term)
      -- Use the declaration's original namespace and preserve any macro scopes.
      let buildName := mkIdentFrom ctx (ctx.getId ++ `build)
      if managed then
        elabCommand (← `(def $buildName : IO (Application $ctx) :=
          buildManaged (fun $scopeId => $body)))
        let tryBuildName := mkIdentFrom ctx (ctx.getId ++ `tryBuild)
        elabCommand (← `(def $tryBuildName : IO (Except BuildFailure (Application $ctx)) :=
          tryBuildManaged (fun $scopeId => $body)))
      else
        elabCommand (← `(def $buildName : IO $ctx := $body))
      for h : i in *...selected.size do
        let ty := types[i]!
        let accessor := mkCIdent (ctxName ++ fields[i]!)
        elabCommand (← `(instance : Has $ctx $ty := ⟨$accessor⟩))

elab_rules : command
  | `(make_context $ctx:ident) => elaborateContext ctx false
  | `(make_managed_context $ctx:ident) => elaborateContext ctx true

/-- Construct one registered bean and its dependency closure as an `IO` action. -/
elab (name := wireTerm) "wire" tyStx:term : term => do
  let ty ← Term.elabType tyStx
  let infos := beanExt.getState (← getEnv)
  let plan := (← visitProvider infos (← selectProvider infos ty) {}).ordered
  if plan.any (·.managed) then
    throwError "[lentil] managed resources require make_managed_context"
  let ids ← valueIdsFor plan
  let types ← plan.mapM fun info => Term.exprToSyntax info.provides
  let mut apps : Array Term := #[]
  for h : i in *...plan.size do
    let info := plan[i]
    let mut depTerms : Array Term := #[]
    for dep in info.deps do
      let j? ← plan.findIdxM? fun p => sameType p.provides dep
      let j := j?.getD plan.size
      unless j < ids.size do throwError "[lentil] internal wire planning error"
      depTerms := depTerms.push ids[j]!
    if info.kind.isComponent then
      let depIds := info.depNames.map mkIdent
      apps := apps.push (← `({ $[$depIds:ident := $depTerms:term],* }))
    else
      let recipe := mkCIdent info.recipe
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

/-- Print the visible bean registry as a Mermaid-style dependency flowchart. -/
syntax (name := beanGraphCmd) "#bean_graph" : command
elab_rules : command
  | `(#bean_graph) => do
      let infos := beanExt.getState (← getEnv)
      logInfo m!"flowchart TD"
      for info in infos do
        if info.deps.isEmpty then logInfo m!"  {info.source}"
        for dep in info.deps do logInfo m!"  {dep} --> {info.source}"

end Lentil
