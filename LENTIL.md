# Lentil: A Dependency-Injection Framework for Lean 4 — Design

*Working name: Lentil (a small bean). Target: Lean 4 with Lake, API idioms as of early 2026.*

## 1. Goals and overall shape

The framework provides Spring-style declarative wiring in a deliberately narrow scope: a single attribute, `@[lentil]`, annotates bean-producing functions and component structures alike, and an application context is assembled and validated for you. The design principle throughout is that **Lean's typeclass resolution engine is the dependency solver**. We never reimplement graph search with unification; we only add a thin metaprogramming layer that (a) turns annotated declarations into typeclass instances of a specific shape, (b) records metadata for diagnostics and code generation, and (c) linearizes the solved graph into a singleton-sharing construction plan at a designated composition root.

The concept mapping:

| Spring Boot | Lentil |
|---|---|
| `@Bean` factory method | `@[lentil]` on a `def` (pure or `IO`-returning) |
| `@Component` class | `@[lentil]` on a `structure` — same attribute, applied to `.mk` |
| `@Autowired` on constructor/field | dissolves: every explicit binder / non-defaulted field is injected |
| ApplicationContext | generated `structure AppContext` + `AppContext.build : IO AppContext` |
| classpath scanning, `@ComponentScan` | persistent environment extension + a shim module of imports |
| `@Primary`, bean overriding | instance/registration priority: `@[lentil (priority := high)]` |
| `@Qualifier("name")` | a newtype — the type system *is* the qualifier |
| `@Profile` | one shim module per profile; the root picks its imports |
| `NoSuchBeanDefinitionException` (startup) | compile error at the composition root, with source positions |
| `BeanCurrentlyInCreationException` (cycles) | compile error at the composition root |
| test ApplicationContext | a test-local shim + root; overrides via priority |
| singleton scope | one `let` binding per bean in the generated `build` |
| prototype scope | `Bean.make` at the use site |

Two consequences of building on typeclasses fall out for free and are worth stating up front. First, resolution, tracing, and debugging inherit all existing tooling: `#synth Lentil.Bean T`, `set_option trace.Meta.synthInstance true`, and instance priorities behave exactly as they do everywhere else in Lean. Second, the "satisfaction proof" the problem statement asks about is not an extra artifact to synthesize — under Curry–Howard it is the instance term that `synthInstance` already produces, and the generated composition root is itself re-checked by the Lean kernel. Section 6 develops this.

## 2. Core model: beans as conditional instances

A *recipe* is a function that produces a value of the *provided type* from zero or more *dependency* arguments. `@[lentil]` reduces every annotated declaration — `def` or `structure` — to registering a recipe. The runtime-facing class is small (the class keeps *bean* as the domain noun; the attribute carries the framework's name):

```lean
namespace Lentil

/-- A constructible bean. `make` is prototype-scoped construction;
    the generated application context does not call it (§5), but it makes
    every bean resolvable and buildable through plain instance search. -/
class Bean (α : Type) where
  make : IO α
```

For a recipe `f : (d₁ : D₁) → ⋯ → (dₙ : Dₙ) → R` (or `→ IO R`), the attribute generates a **conditional instance**:

```lean
instance instBean_f [Bean D₁] ⋯ [Bean Dₙ] : Bean R where
  make := do return f (← Bean.make) ⋯ (← Bean.make)   -- `←` on f itself if effectful
```

The conditionality is the load-bearing trick. Registering a bean performs **no search at all** — the generated instance only mentions types already in scope in `f`'s signature, so it always elaborates, regardless of whether beans for `D₁ ⋯ Dₙ` exist yet, are defined later in the file, or live in a module that hasn't been written. All resolution is deferred to the point where a `Bean R` goal is actually posed — the composition root — where every registered instance is visible through imports. This is exactly Spring's phase separation (register during scan, resolve at context refresh), obtained structurally rather than by mutable-container discipline.

Read logically, each generated instance is a Horn clause and the registry is a Horn theory:

```
Bean D₁ ∧ ⋯ ∧ Bean Dₙ → Bean R
```

An injection site poses the query `Bean T`. Lean's typeclass resolution is a tabled resolution procedure over precisely these clauses, so satisfiability checking, transitive closure, memoization of shared subgoals, and unification-based matching of provided types against requested types are all inherited. For the monomorphic registries in scope here the theory is propositional (ground) Horn — satisfiability is decidable in linear time, and instance search terminates by construction. Cyclic bean definitions (A needs B, B needs A) admit no well-founded derivation, so the query correctly *fails* rather than looping — tabling suspends the self-dependent goal and no productive derivation exists. Section 6 discusses how we turn that terse failure into a Spring-quality diagnostic.

Because matching is unification against the provided type, two further Spring features cost nothing:

**Qualifiers are types.** `def PrimaryDb := DataSource` is semireducible, so instance search will *not* unfold it: a bean of type `PrimaryDb` and a bean of type `DataSource` are distinct registry keys, while `abbrev ReadOnlyDb := DataSource` (reducible) aliases into the same key. The `def`-newtype (or a one-field structure) is the idiomatic `@Qualifier`; no string names, and misuse is a type error.

**Generic beans exceed Spring.** Nothing prevents `@[lentil] def cacheOf [Bean Config] : Cache α` from generating a parametrized instance; the engine instantiates `α` per injection site. Spring cannot express this (erasure); we get it from unification. The v1 scope stays monomorphic (see §10) because generic recipes reintroduce the possibility of non-terminating search that ground registries rule out, but the design accommodates it without structural change.

## 3. Surface syntax

### 3.1 `@[lentil]` on a `def`

The rules, stated once and used everywhere:

**Dependencies are the explicit binders as written; the provided type is the stated result type.** This resolves the ambiguity that curried signatures create. In

```lean
@[lentil]
def router (us : UserService) : Request → IO Response := fun req => ...
```

`UserService` is a dependency and the provided type is `Request → IO Response` — a handler function is a perfectly good bean. Had we operated on the elaborated (fully uncurried) type, `Request` would wrongly become a dependency. The attribute therefore reads the declaration's binder syntax (equivalently: the value's outer lambda telescope, which matches the syntactic binders), not the flattened arrow type.

**Effects.** If the stated result type is `IO R` (v1 also accepts `BaseIO R`, lifted), the recipe is *effectful* and provides `R`; otherwise it is pure and is lifted with `pure` in the generated instance. Effectfulness is recorded in the registry so the composition root can preserve purity where it exists (§5).

```lean
@[lentil] def appConfig : IO AppConfig := AppConfig.load "app.toml"   -- effectful, zero-ary
@[lentil] def dataSource (cfg : AppConfig) : IO DataSource :=          -- effectful, one dep
  DataSource.connect cfg.dbUrl
@[lentil] def userRepo (ds : DataSource) : UserRepo := { ds }          -- pure
```

**Binder discipline.** Explicit binders are injected. Instance-implicit binders (`[Monad m]`, `[BEq k]`) are *not* beans — they are passed through onto the generated instance and resolved by ordinary typeclass search, which is almost always what the author means. Implicit binders are permitted only when determined by the explicit binders or result type; otherwise the attribute rejects the declaration at annotation time. The provided type and all dependency types must be closed, monomorphic terms of type `Type` (the `IO` in `Bean.make` pins us to `Type 0`; a universe-polymorphic pure-only variant is possible but out of scope).

**Priorities.** `@[lentil high]` (or a numeral) flows into both the generated instance's priority and the registry entry. Where several beans provide one type, priority is the `@Primary` mechanism; the root's ambiguity check (§6.4) treats a unique maximum as intentional override and anything else as an error.

### 3.2 `@[lentil]` on a `structure`

A structure declaration already *is* a constructor function: `S.mk`. So the same attribute accepts structures directly: it runs the recipe pipeline of §3.1 on `S.mk`, with one refinement — **fields with default values are not dependencies**; the generated instance supplies the default. Everything else (registry entry, conditional instance, diagnostics) is byte-identical code.

```lean
@[lentil]
structure UserService where
  repo  : UserRepo
  cfg   : AppConfig
  clock : Clock := Clock.system      -- defaulted ⇒ not injected

-- generates:
-- instance [Bean UserRepo] [Bean AppConfig] : Bean UserService where
--   make := return { repo := (← Bean.make), cfg := (← Bean.make) }
```

There is deliberately no second attribute: the target's declaration kind already carries exactly the distinction a `@Component` spelling would encode, so a second name would add vocabulary without information. `@[lentil]` on a `def` reads as Spring's `@Bean`; `@[lentil]` on a `structure` reads as `@Component`. (Structures with more than one constructor — i.e., arbitrary inductives — are rejected in v1; annotate a factory `def` instead.)

### 3.3 `@[lentil_config "PREFIX_"]` for environment-backed beans

Configuration properties are a composition of the independent `Config.Config`
package and Lentil's ordinary bean model. The declaration is intentionally
self-contained:

```lean
open EnvConfig

@[lentil_config "APP_"]
structure AppConfig where
  databaseUrl : String
  workers : Nat := 4
```

The attribute performs four compile-time steps. It invokes Config's existing
`FromEnv` deriving handler, emits `EnvPrefix AppConfig := ⟨"APP_"⟩` for
compatibility with `loadConfig`, emits a compiled zero-argument loader
equivalent to `loadConfigWith AppConfig "APP_"`, and registers that loader
through the same recipe pipeline as `@[lentil]`. Its registry kind retains the
source structure and literal prefix for diagnostics and code generation. The
result is an effectful, dependency-free `Bean AppConfig`; configuration fields
are populated by `Config.Config`, not treated as injectable bean dependencies.

The prefix string is exact. In particular, callers include the trailing
underscore when that is their environment naming convention. An empty prefix
is valid. `@[lentil_config "APP_" high]` and numeric priorities use the same
selection rules as ordinary beans. Applying both `lentil` and `lentil_config`
to one declaration is rejected. Writing `deriving FromEnv` as well is
redundant (and tolerated idempotently), while a separate `EnvPrefix` instance
should be omitted because the annotation owns that declaration-level policy.

The same restrictions as Config's deriving mechanism apply: the target is a
closed, monomorphic structure and `extends` is not supported. At runtime,
`loadConfig AppConfig`, `wire AppConfig`, direct `Bean.make`, and a generated
context all use the same environment decoding logic; a context evaluates the
configuration recipe once like any other singleton bean.

The dependency direction stays one-way. `Config.Config` defines environment
decoding and loaders without importing Lentil. `Lentil.Elab` imports Config and
adds the integration attribute, so applications that only need Config retain a
standalone package and test graph.

### 3.4 `@[autowired]` dissolves

Spring needs `@Autowired` because a Java class has many members and the container must know which ones to populate, by reflection, after construction. In this design injection happens in exactly one place — the arguments of a recipe — and the recipe's signature already declares them. There is nothing left for a field annotation to mark: every explicit binder of an annotated `def` and every non-defaulted field of an annotated `structure` is autowired, full stop. Opting a field *out* is expressed by giving it a default value, which is simultaneously the policy for what to use instead — strictly more information than `@Autowired(required = false)`.

The residual legitimate use — "give me a bean *here*, outside any recipe," e.g. at `main` or in a test — is a term, not an annotation, so the third modifier surfaces as a term-level elaborator:

```lean
def main : IO Unit := do
  let svc ← wire UserService     -- builds UserService and its closure, shared, in IO
  ...
```

`wire T` is the injection-site form; it triggers the same planning as the application context (§5) but rooted at a single type.

## 4. The classpath-scanning analog

Lean's attribute data propagates through **persistent environment extensions**: entries written when a module elaborates are serialized into its `.olean` and merged into the environment of every module that (transitively) imports it. So the true analog of the classpath is *the import closure of the module you are elaborating*. "Scanning" requires no filesystem walk and no reflection — if a module is imported, its beans are registered; if it is not, they do not exist, exactly like a jar missing from the classpath.

The practical consequence is the one anticipated in the problem statement: there must be some module whose import closure covers all bean-defining modules, and validation/generation must run there. The baseline, sufficient answer is the manual shim:

```lean
-- App/Beans.lean — the "component scan"
import App.Config
import App.Db
import App.Users
import App.Http
```

and the composition root imports the shim. Two refinements are worth designing in:

**Generated shim.** Lake can produce the shim mechanically: a small script or library facet that globs the source tree of a target library and writes `App/Beans.lean` importing every module (harmless to over-import; beans are inert data until a root asks for them). This is `@ComponentScan(basePackages = "app")` — the directory is the package. A `lake exe lentil-scan App` developer command is the minimal version; a facet makes it automatic per build. Either way the shim is checked into or generated under the build directory and stays boring.

**Module-system note.** Under the module system (`module` / `public import`), what matters for us is that the shim's imports make the bean modules' environment data available to elaboration of the root; a plain (non-`public`) `import` suffices for that, since we consume the extension during elaboration and re-export nothing. The generated-code path (§5) references recipe functions by name, so bean *definitions* must be usable, not merely visible as metadata — the shim should import them normally, which the generator does anyway.

One honest caveat inherited from the classpath analogy: **the check is only as complete as the root's imports.** A bean registered in a module nobody imports is invisible, and a missing-bean error can therefore mean either "never annotated" or "not imported here." The diagnostic layer (§6.4) distinguishes these two hypotheses explicitly in its error text, because with a manual shim the second is the common mistake.

## 5. The composition root: singletons, sharing, and generated code

Conditional instances alone give *prototype* semantics: composing `make` actions re-executes shared dependencies once per demand — referentially transparent and harmless for pure beans, wrong for effectful ones (two connection pools out of a diamond dependency). Spring's default is singleton scope, and the design recovers it **at compile time, by let-binding in generated code**, rather than at runtime via a type-indexed memo table. The runtime container is just a structure; wiring is just a `do` block; there is no magic left by the time the program runs, and everything the framework did is auditable with `#print`.

The composition root is a command in the root module (after the shim import):

```lean
make_context AppContext
```

Elaboration of `make_context` does the following. For every registered bean type `T` it poses `synthInstance (Bean T)` — this is the entire search, delegated. It then walks each returned instance term: the head constant of every node is a generated instance name, which the registry maps back to its recipe; the node's instance-implicit arguments are the sub-derivations, in the recipe's binder order. A memoized DFS keyed on the (normalized) provided type visits each distinct bean exactly once, yielding both the topological order and the sharing structure — Kahn's algorithm is unnecessary because the derivation term already is the DAG; linearization is the only "algorithm" the framework owns, and it is a ~40-line fold. Finally it emits ordinary declarations:

```lean
structure AppContext where
  appConfig   : AppConfig
  dataSource  : DataSource
  userRepo    : UserRepo
  userService : UserService
  router      : Request → IO Response

def AppContext.build : IO AppContext := do
  let cfg ← appConfig                      -- effectful recipe: bound with ←
  let ds  ← dataSource cfg
  let r   := userRepo ds                   -- pure recipe: plain let, stays pure
  let svc : UserService := { repo := r, cfg }
  let rt  := router svc
  return { appConfig := cfg, dataSource := ds, userRepo := r, userService := svc, router := rt }
```

Each bean is bound exactly once (singleton), effectful recipes run exactly once and in dependency order, pure recipes stay pure, and the diamond on `AppConfig` (used by both `dataSource` and `UserService`) is shared by construction. Field names derive from recipe names (components: lower-camel of the type name), with deterministic suffixing on collision. Alongside the structure, the command generates accessor instances for reader-style consumption:

```lean
class Has (Γ : Type) (α : Type) where get : Γ → α
-- generated per field:  instance : Has AppContext UserRepo := ⟨(·.userRepo)⟩
```

so downstream code can be written against `[Has Γ UserRepo]` without naming the concrete context — useful when several roots (prod, test) coexist.

Three details of the planner deserve note.

**Manual instances remain first-class.** If the planner encounters an instance term whose head is *not* a registry-known name — a hand-written `instance : Bean Clock := ⟨getSystemClock⟩` — it falls back to binding `let x ← inst.make` for that node. Sharing is still correct (the binding is keyed by type, so it happens once per context), only the direct-call codegen and rich diagnostics are lost for that node. The `Bean` class is thus the extensibility floor; the attributes are ergonomics on top, not a closed world.

**`wire T` is the same planner, rooted at one type**, emitting an anonymous `do` block of type `IO T` instead of a named structure. It serves entry points, tests, and partial graphs; because it plans at elaboration time, a missing transitive dependency is a compile error at the `wire` site.

**Scopes.** Singleton is the context default as above. Prototype is spelled `Bean.make` (or `(← wire T)` in a loop) — deliberately explicit at the use site. Request-style scopes are out of the narrow scope; the natural encoding is a bean *of function type* `RequestCtx → T`, which the binder/return rule already supports.

**Tests and overriding.** A test module writes its own shim importing production beans plus overrides:

```lean
@[lentil (priority := high)] def fakeDs : DataSource := DataSource.inMemory
make_context TestContext
```

Priority resolves the ambiguity in the override's favor under the uniqueness rule (§6.4); a `exclude_bean App.Db.dataSource` root-command that filters the registry before planning covers the cases priority can't express (Spring's `excludeFilters`). Because contexts are just modules, "test application context" needs no framework support at all — it is a different root with different imports.

## 6. Checking semantics: what is provable, what is synthesized, and by whom

This section addresses the problem statement's core question directly. Define the property we care about:

> **Wiring satisfaction.** For every registered recipe and for every injection site, each required dependency type is provided by exactly one (modulo priority) registered bean, and the induced graph admits a well-founded construction order.

### 6.1 The naive proof obligation, and why it dissolves

The naive formalization the problem statement anticipates would define a registry object, a satisfaction predicate, and then demand, per bean, a proof `Satisfies registry T`, plus a satisfaction theorem per injection site. Written as inductive predicates over a reified registry these proofs are indeed trivial — chains of constructor applications mirroring the dependency graph — and writing them by hand would be absurd busywork; synthesizing them by a bespoke tactic would be reimplementing search.

The trick that makes this dissolve is to phrase satisfaction so that **the proposition is a typeclass goal and the proof is the instance term**. `Bean T` with the conditional instances of §2 *is* the satisfaction predicate in shallow embedding: a derivation of `Bean T` exists iff `T` is constructible from the registry, and `synthInstance` both decides the question and produces the witness. Under Curry–Howard nothing further needs synthesizing — the "satisfaction theorem" for an injection site is the elaborated instance term, and it is not merely a certificate but the executable wiring plan itself (§5 consumes it). The engine that synthesizes these proofs is the one the problem statement hoped to reuse: Lean's own tabled resolution, complete for the ground Horn fragment the registry lives in (§2). This is the sense in which the proofs "follow simple relational criteria": the criteria are Horn clauses over the provides/requires relation, and resolution is their proof search.

There is a second, easily missed layer of assurance: **the kernel re-checks the generated composition root.** `AppContext.build` is an ordinary definition; if the wiring were type-incorrect — a recipe applied to a wrong-typed dependency, a use before construction — the root module would not compile. Acceptance of the generated code by the kernel is a machine-checked theorem that the assembled context is well-typed and its construction well-ordered, obtained with zero proof engineering. What the kernel does *not* independently re-derive is the meta-level bookkeeping (that the planner bound each type once, that ambiguity policy was applied); those properties live in ~200 lines of auditable planner code, and §6.2 shows how to certify the interesting ones if desired.

### 6.2 The deep embedding, if theorem objects are wanted

If actual `theorem` objects are desired — for audit, or to prove *policies* beyond satisfaction — the registry metadata supports a reflection step. A root command `certify_beans` emits a reified graph and a kernel-checked satisfiability theorem:

```lean
structure RegistrySpec where
  nodes : List (Name × List Name)      -- provided-type key ↦ dependency keys
  deriving Repr, DecidableEq

def RegistrySpec.closure (R : RegistrySpec) : List Name := ...   -- worklist fixpoint, fuel |R.nodes|
def RegistrySpec.wired (R : RegistrySpec) : Bool :=
  R.nodes.all fun (_, deps) => deps.all (· ∈ R.closure)

-- emitted by `certify_beans`:
def appRegistry : RegistrySpec := ⟨[(`AppConfig, []), (`DataSource, [`AppConfig]), ...]⟩
theorem app_wired : appRegistry.wired = true := by decide
```

`decide` runs the closure computation inside the kernel — fine at application scale (hundreds of nodes); `native_decide` is available beyond that at the cost of trusting the compiler. The faithfulness of `appRegistry` to the actual instances is by construction of the (meta-level) emitter, so the theorem's real value is not extra soundness — §6.1 already covers satisfaction — but that the reified graph is a **decidable substrate for architectural policy**:

```lean
theorem no_repo_uses_service :
    appRegistry.noEdgesMatching
      (fun a b => (`App.Repo).isPrefixOf a && (`App.Service).isPrefixOf b)
      = true := by decide
```

Layering rules, "at most one effectful bean touches the network," bounded dependency depth — ArchUnit-style checks become one-line theorems over `RegistrySpec`. This is the payoff of the deep path; it is optional and additive.

Orthogonally, because wiring is type-directed, **semantic guarantees ride along in the bean types themselves**: a recipe may provide `{ ds : DataSource // ds.migrated }` and every consumer then holds the invariant by construction. The framework needs no feature for this; it is ordinary dependent typing, and it is a form of "provable bean semantics" Spring cannot approximate.

### 6.3 Cycles and uniqueness

Cyclic definitions admit no well-founded derivation, so `synthInstance` fails on them (§2) — correct, but indistinguishable in the raw failure from a missing bean. Spring's answer at runtime (`BeanCurrentlyInCreationException` with the cycle path) is matched at compile time by the diagnostic layer: on any root failure, walk the *metadata* graph (not the engine) to classify the cause — a genuinely absent provider, or a cycle, reported with the full path `A → B → A` and each recipe's source location. We do not support Spring's lazy-proxy escape hatch for cycles: Lean has no proxies, structures are strict, and a cycle is virtually always a design smell; the documented workaround is breaking the cycle with a function-typed or `Thunk`-typed dependency, which makes the latency explicit in a type.

Uniqueness is a policy question, not a provability question, and pure instance search would *silently* resolve it (by priority, then recency) — acceptable for typeclasses, wrong for a DI container. The root check therefore queries the registry index directly: for each provided type with multiple recipes, demand a unique maximum priority; report anything else as an ambiguity error naming all candidates (Spring's `NoUniqueBeanDefinitionException`, at compile time). This is the one place the design deliberately does *not* defer to the engine's native behavior.

### 6.4 Diagnostics

The division of labor: **the engine searches; the metadata explains.** `synthInstance` failures are terse ("failed to synthesize `Bean DataSource`"), so the validator re-drives the failure top-down over the registry to localize it — for each unsatisfied node it can name the requiring recipe, the parameter, both source locations (stored `declarationRanges`), and distinguish the §4 hypotheses:

```
error: [lentil] no bean provides `DataSource`
  required by bean `App.Users.userRepo` (App/Users.lean:12:0), parameter `ds`
  registry contains 4 beans; none provide this type.
  a def `App.Db.dataSource : IO DataSource` exists but is not registered —
  missing `@[lentil]`, or is `App.Db` not imported by the scan shim `App.Beans`?
```

The near-miss hint is cheap: scan the environment for constants whose result type unifies with the missing type and report registration/import status. Ambiguity and cycle reports come from §6.3. All of these attach to precise source ranges, so they render as ordinary in-editor squigglies — a categorical improvement over discovering wiring errors at service startup.

## 7. Where each check runs: the build-stage matrix

The problem statement asks where satisfiability checking belongs. The answer is layered — each property is checked at the earliest stage that can see enough of the world, and nothing is left for process start except genuine environmental effects:

| Stage | What is checked / produced | Mechanism |
|---|---|---|
| Attribute application (per-decl) | recipe shape: binder discipline, closed monomorphic types, effect normalization, structure-kind rules | attribute handler; immediate in-editor error on the offending declaration |
| Composition-root elaboration | full satisfiability, uniqueness/ambiguity, acyclicity; container + `build` codegen; kernel re-checks the generated defs | `make_context` / `validate_beans` / `wire`: `synthInstance` per node + registry diagnostics |
| Post-compile validation (optional) | same checks over compiled artifacts, no root module required | `lake exe lentil-verify`: import `.olean`s, run the same validator as a program |
| Process start | nothing structural; only effect failures (config file absent, DB unreachable) | `AppContext.build : IO AppContext` |

**Attribute time cannot check satisfiability** and must not try: dependencies may be registered later or elsewhere, and eager checking would reintroduce declaration-order sensitivity — the precise disease the conditional-instance encoding cures. It checks only local shape, which has the pleasant effect that every shape error points at the bean author's own code.

**Root elaboration is the primary stage.** It is "compile time" in the honest sense — inside the compiler, during elaboration of the one module that imports the shim — and it is automatically incremental: Lake rebuilds reverse-dependencies, so touching any bean module re-elaborates the root and re-validates the graph. Errors carry source positions and appear in the editor. Prefer `make_context` as the forcing function (you need the context anyway); `validate_beans` exists for roots that want checking without codegen.

**The post-compile stage is a driver, not a second implementation.** Because registration data lives in persistent environment extensions, a ~50-line executable can `importModules` the compiled application, read the same registry, and run the same validator functions — no elaboration, no source. It exists for topologies where root elaboration is insufficient: CI jobs that validate several deployment assemblies against one build; plugin architectures where the final module set is assembled outside Lean (the "deployment manifest" becomes the import list handed to the driver); or monorepos wanting a fast wiring gate without rebuilding roots. When a single application root exists, this stage is redundant and can be skipped.

**Runtime retains only what is genuinely dynamic.** Bean presence, uniqueness, order, and type-correctness are all discharged statically, so `build` failures mean the *world* misbehaved, not the wiring. The one Spring feature that is irreducibly runtime — `@ConditionalOnProperty`-style presence decided by live configuration — is out of scope by design; its nearest static analog is one shim per profile (§4), and its honest dynamic encoding is a bean of type `Option T`, which forces consumers to handle absence in the type.

## 8. Implementation sketch

All machinery below is standard Lean 4 metaprogramming — the same facilities Mathlib's attributes (`@[ext]`, `@[simps]`) and deriving handlers use. Field names are abbreviated where signatures are version-sensitive; pin against your toolchain. The framework is one Lake package; because attribute registration runs in `initialize` blocks, user code simply depends on and imports it — no build-plan exotica.

### 8.1 Registry: a persistent environment extension

```lean
structure BeanInfo where
  decl      : Name          -- the recipe (a def, or a structure's `.mk`)
  inst      : Name          -- the generated Bean instance
  provides  : Expr          -- closed, monomorphic provided type
  deps      : Array Expr    -- injected binder types, in order
  effectful : Bool
  prio      : Nat
  deriving Inhabited

initialize beanExt :
    SimplePersistentEnvExtension BeanInfo (Array BeanInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := Array.push
    addImportedFn := fun arrs => arrs.flatten
  }
```

Entries (including `Expr`s, which must be closed — guaranteed by the shape check) serialize into `.olean`s and merge on import; `beanExt.getState env` at the root sees the full import closure plus local entries. This *is* the classpath. A secondary index `inst ↦ BeanInfo` is derived on first use for the planner's reverse lookup.

### 8.2 The attribute

```lean
initialize registerBuiltinAttribute {
  name  := `lentil
  descr := "register this declaration (def or structure) as a bean recipe"
  applicationTime := .afterTypeChecking
  add   := fun declName stx kind => do
    let prio ← parsePriority stx
    MetaM.run' do
      let recipe ← analyzeRecipe declName        -- §3 rules; throws shape errors here
      let instName ← mkConditionalInstance recipe prio
      modifyEnv (beanExt.addEntry · { recipe with inst := instName, prio })
}
```

`analyzeRecipe` distinguishes the target kind: for a `def`, it takes the syntactic binder telescope as dependencies and the stated result type (unwrapping one `IO`) as provided; for a structure, it fetches the constructor (`getStructureCtor`), drops defaulted fields, and proceeds identically — this dispatch on declaration kind is all it takes for one attribute to cover both targets. `mkConditionalInstance` builds, under a local telescope of instance binders `[Bean Dᵢ]`, the `make` body applying the original recipe to `(← Bean.make)` per dependency, then `addDecl`s the definition and registers it via `addInstance` with the requested priority. Roughly 150 lines including error reporting; unsupported targets (multi-constructor inductives, theorems, opaque constants) are rejected here with a shape error.

### 8.3 The planner (shared by `make_context`, `wire`, `validate_beans`)

```lean
partial def visit (ty : Expr) : PlannerM FVarId := do
  let ty ← normalizeKey ty                          -- instantiate mvars, whnfR modulo reducible
  if let some fv := (← get).bound[ty]? then return fv
  let inst ← synthInstance (← mkAppM ``Bean #[ty])  -- ALL search delegated here
  match (← lookupRegistry inst.getAppFn) with
  | some info => do
      let args ← subDerivations inst                -- instance-implicit args, binder order
      let deps ← args.mapM fun a => visit (← beanGoalType a)
      emitBinding ty info deps                      -- `let x := recipe deps` or `let x ← ...`
  | none      => emitFallback ty inst               -- `let x ← inst.make` (manual instance)
```

The accumulated bindings are, by memoized-DFS construction, a topologically ordered singleton plan; `make_context` wraps them in a structure + `build` def (built under `withLocalDecl` telescopes and `mkLetFVars`, then `addDecl`), `wire` returns the closing expression inline, and `validate_beans` discards them, running `visit` per registered type inside `try/catch` to collect *all* failures before formatting §6.4 diagnostics from the metadata graph. Note the planner never inspects `make` bodies — composed actions are opaque and would defeat sharing; it always re-derives the plan from original recipes, using instance terms only for *selection*.

### 8.4 Root commands and the post-compile driver

```lean
elab "make_context" name:ident : command => ...
elab "validate_beans" : command => ...
elab "wire" t:term : term => ...
elab "#bean_graph" : command => ...   -- dump the registry as Mermaid/DOT, from metadata
```

The post-compile driver reuses everything:

```lean
def main (mods : List String) : IO UInt32 := do
  -- sketch: exact import API per toolchain (initSearchPath + importModules/withImportModules)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  (validateRegistry (beanExt.getState env)).run env   -- same functions as `validate_beans`
```

### 8.5 Cost

At the root, one `synthInstance` per bean over a ground Horn theory — effectively Datalog on a few hundred nodes, dwarfed by ordinary elaboration of any real module. Registration adds one small instance per bean. There is no runtime cost at all beyond the user's own constructors: the built context is a plain structure, and `build` is code you could have written by hand — which is the point.

## 9. Worked example, end to end

```lean
-- App/Config.lean
import Lentil
structure AppConfig where dbUrl : String; tablePrefix : String
@[lentil] def appConfig : IO AppConfig := AppConfig.load "app.toml"

-- App/Db.lean
import Lentil
import App.Config
structure DataSource where conn : Connection
@[lentil] def dataSource (cfg : AppConfig) : IO DataSource :=
  DataSource.connect cfg.dbUrl

-- App/Users.lean
import Lentil
import App.Db
structure UserRepo where ds : DataSource
@[lentil] def userRepo (ds : DataSource) : UserRepo := { ds }

@[lentil]
structure UserService where
  repo  : UserRepo
  cfg   : AppConfig
  clock : Clock := Clock.system

-- App/Http.lean
import Lentil
import App.Users
@[lentil] def router (svc : UserService) : Request → IO Response :=
  fun req => handleUsers svc req

-- App/Beans.lean  (the scan shim — manual or Lake-generated)
import App.Config
import App.Db
import App.Users
import App.Http

-- Main.lean  (the composition root)
import App.Beans
make_context AppContext

def main : IO Unit := do
  let ctx ← AppContext.build
  Server.serve ctx.router
```

`make_context` synthesizes `Bean` derivations for the five registered types, recovers the DAG `appConfig ← dataSource ← userRepo ← userService ← router` with the diamond `appConfig → {dataSource, userService}`, and emits exactly the `AppContext` / `AppContext.build` shown in §5 — `appConfig` and `dataSource` bound with `←` once each, the pure recipes with `:=`, every bean a singleton by construction. Deleting the `@[lentil]` on `dataSource` moves the failure from service startup (Spring) to a squiggle under `make_context` with the §6.4 message naming `userRepo`'s `ds` parameter and suggesting the missing registration or import. Adding a second `DataSource` bean without a priority yields the ambiguity error naming both candidates; annotating the test double `@[lentil (priority := high)]` in a test root resolves it in the double's favor.

## 10. Limitations and extensions

**v1 restrictions.** Monomorphic, `Type 0` provided types (the `IO` in `make` forces the universe); single-constructor structures for the structure form of `@[lentil]`; effects fixed to `IO`. Each is a scoping decision, not a wall: generic beans need only a termination policy for the now non-ground search (§2); a universe-polymorphic pure fragment can coexist with the effectful one; and the effect could be any user monad `M` with the class generalized to `Bean (m := M) α` at the price of a `MonadLiftT` constraint surface.

**Cycles are errors, permanently.** No proxy-based lazy injection (§6.3); `Thunk`/function-typed dependencies are the sanctioned escape and keep the latency visible in types.

**Cross-package composition.** Two libraries registering beans for the same type meet the ambiguity rule at whatever root imports both; the root decides by priority or `exclude_bean`. This makes the root — not a mutable global — the single place where an application's bean set is defined, which is the design's overall stance: *Spring's container is a runtime object; Lentil's container is a module.*

**What carries over least.** Runtime-conditional bean presence (`@ConditionalOnProperty`) and mutation-era idioms (setter injection, context refresh mid-flight) have no faithful static analog and are deliberately not imitated; §7 gives the honest encodings.

**Natural next steps.** `#bean_graph` visualization (trivial from metadata); the deep-embedding `certify_beans` with policy theorems (§6.2); generic beans; a `Has`-polymorphic reader layer over generated contexts; Lake facet for shim generation (§4).

---

### Summary of the design's answers to the posed questions

**A single attribute**, `@[lentil]`, covers both Spring concepts through its target's declaration kind: on a `def` it registers the function as a recipe (explicit binders = autowired dependencies, stated result type = provided type, `IO` detected and normalized — the `@Bean` role); on a `structure` it applies the identical pipeline to the constructor with defaulted fields exempt (the `@Component` role), so no second modifier is needed. **`@Autowired` dissolves** into the binder/field rules, leaving only a term-level `wire T` for entry points. **Classpath scanning** is the import closure of a shim module — persistent environment extensions make attribute data flow through imports exactly like a classpath, and the shim can be Lake-generated. **Provable semantics** requires no per-bean proof supply: phrased as conditional typeclass instances, the registry is a ground Horn theory, satisfaction propositions are `Bean T` goals, and Lean's tabled instance resolution is precisely the proof synthesizer the problem statement hoped exists — the derivation it returns doubles as the wiring plan, and the kernel independently re-checks the generated composition root. A reflected `RegistrySpec` with `by decide` provides literal theorem objects and architectural-policy proofs where wanted. **The check runs at compile time**, split between attribute application (local shape) and composition-root elaboration (satisfiability, uniqueness, acyclicity — with in-editor diagnostics), with an optional post-compile driver reusing the same validator over `.olean`s for CI and multi-assembly topologies; runtime keeps only environmental effect failures. **Reuse of the inference engine is total for search**: unification, transitive resolution, memoization, priorities, and tracing all come from `synthInstance`; the framework's only owned algorithm is the linearization of an already-found derivation into a singleton-sharing `do` block.
