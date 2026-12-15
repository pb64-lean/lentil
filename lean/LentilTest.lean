import Lentil
import Config.Config
import Test.LentilConfigFixture

open Lentil
open EnvConfig

/-! The quoted name already resolves to an unrelated global structure. -/
structure Ctx where unrelated : Nat

namespace Demo
macro "makeTestContext" : command => do
  let builder := Lean.mkIdent (← Lean.MonadQuotation.addMacroScope `Ctx.build)
  `(make_context Ctx
    example : IO FoobarConfig := do return Lentil.get (← $builder:ident))
makeTestContext
end Demo

/-! A swapped dependency and instance still typecheck when both have type C. -/
class C where value : Nat
instance : C := ⟨2⟩
@[lentil] def providedC : IO C := pure ⟨1⟩
@[lentil] def arguments (x : C) [y : C] : Nat × Nat := (x.value, y.value)

/-! The map's equality is fixed at registration. The recipe's instance is ambient. -/
@[lentil] def providedEq : IO (BEq Nat) := pure ⟨fun _ _ => false⟩
@[lentil] def scores : Std.HashMap Nat Nat := Std.HashMap.ofList [(1, 42)]
@[lentil] def checkScores (m : Std.HashMap Nat Nat) (eq : BEq Nat) [ambient : BEq Nat] :
    Nat × Bool × Bool := (m.getD 1 0, eq.beq 1 1, ambient.beq 1 2)

private def wireWithOverride : IO (Nat × Bool × Bool) := do
  letI : BEq Nat := ⟨fun _ _ => true⟩
  wire (Nat × Bool × Bool)

@[lentil] def build : Nat := 7
make_context build_2
make_managed_context MixedContext

structure Config where value : Nat
structure Repo where config : Config
structure NumericPriority where value : Nat

@[lentil] def config : IO Config := pure ⟨41⟩
@[lentil high] def testConfig : Config := ⟨99⟩
@[lentil 5000] def numericConfig : Config := ⟨77⟩
@[lentil 1500] def numericPriority : NumericPriority := ⟨1500⟩
@[lentil] def repo (cfg : Config) : Repo := ⟨cfg⟩

structure LeftBranch where shared : IO.Ref Nat
structure RightBranch where shared : IO.Ref Nat
structure LateDependency where value : Nat
structure EarlyConsumer where dependency : LateDependency

@[lentil] def shared : IO (IO.Ref Nat) := IO.mkRef 0
@[lentil] def leftBranch (ref : IO.Ref Nat) : LeftBranch := ⟨ref⟩
@[lentil] def rightBranch (ref : IO.Ref Nat) : RightBranch := ⟨ref⟩
@[lentil] def earlyConsumer (dependency : LateDependency) : EarlyConsumer := ⟨dependency⟩
@[lentil] def lateDependency : LateDependency := ⟨123⟩

@[lentil]
structure Service where
  repo : Repo
  label : String := "lentil"

@[lentil]
structure DerivedDefault where
  config : Config
  mirror : Config := config

#synth FromEnv FoobarConfig
#synth EnvPrefix FoobarConfig
#synth Bean FoobarConfig

/-! Configuration beans participate in the same priority rules as other beans. -/
private def selectedConfig : IO PriorityConfig := wire PriorityConfig

@[lentil 1300]
def priorityOverride : PriorityConfig := ⟨99⟩

/-! Distinct declaration paths and a natural suffix must survive field allocation. -/
structure Tag (n : Nat) where value : Nat
@[lentil] def A.fetch : Tag 1 := ⟨1⟩
@[lentil] def A_fetch : Tag 2 := ⟨2⟩
@[lentil] def B.fetch : Tag 3 := ⟨3⟩
@[lentil] def fetch_2 : Tag 4 := ⟨4⟩

validate_beans
namespace Demo
make_context TestContext
end Demo

#synth Bean Service
#synth Has Demo.TestContext Service
#synth Has Demo.TestContext FoobarConfig

namespace Diamond

structure Node (level : Nat) (right : Bool) where value : Nat

@[lentil] def left : Node 0 false := ⟨1⟩
@[lentil] def right : Node 0 true := ⟨1⟩

-- Each pair shares both parents. Twelve layers give 4096 paths to two leaves.
run_cmd do
  for level in [1:13] do
    let prev := Lean.Syntax.mkNumLit (toString (level - 1))
    let curr := Lean.Syntax.mkNumLit (toString level)
    for side in [false, true] do
      let name := Lean.mkIdent <| .mkSimple s!"node{level}_{side}"
      let branch ← if side then `(true) else `(false)
      Lean.Elab.Command.elabCommand (← `(
        @[lentil] def $name (l : Node $prev false) (r : Node $prev true) : Node $curr $branch :=
          ⟨l.value + r.value⟩))

set_option maxHeartbeats 100000 in
validate_beans

set_option maxHeartbeats 100000 in
def root : IO (Node 12 true) := wire (Node 12 true)

end Diamond

def main : IO Unit := do
  let ctx ← Demo.TestContext.build
  unless (← Bean.make (α := Nat × Nat)) == (1, 2) do
    throw <| IO.userError "Bean.make changed the order of dependency and instance arguments"
  unless (← wire (Nat × Nat)) == (1, 2) do
    throw <| IO.userError "wire shadowed the ambient instance"
  unless (← wireWithOverride) == (42, false, true) do
    throw <| IO.userError "wire changed the map's equality or shadowed the local instance"
  let plain ← build_2.build
  unless plain.checkScores == (42, false, false) do
    throw <| IO.userError "plain context changed the map's equality"
  unless plain.build_3 == 7 && plain.arguments == (1, 2) do
    throw <| IO.userError "plain context captured its type name or the ambient instance"
  (← MixedContext.build).use fun mixed => do
    unless mixed.checkScores == (42, false, false) do
      throw <| IO.userError "managed build changed the map's equality"
    unless mixed.arguments == (1, 2) do
      throw <| IO.userError "managed build shadowed the ambient instance"
  match ← MixedContext.tryBuild with
  | .error failure => throw failure.error
  | .ok app => app.use fun mixed => do
    unless mixed.checkScores == (42, false, false) do
      throw <| IO.userError "managed tryBuild changed the map's equality"
    unless mixed.arguments == (1, 2) do
      throw <| IO.userError "managed tryBuild shadowed the ambient instance"
  unless (← Diamond.root).value == 4096 do
    throw <| IO.userError "wire lost a branch in the layered diamond"
  unless ctx.fetch.value == 1 && ctx.A_fetch.value == 2 && ctx.fetch_3.value == 3 &&
      ctx.fetch_2.value == 4 && ctx.build_2 == 7 do
    throw <| IO.userError "colliding context fields lost their providers"
  unless ctx.service.repo.config.value == 99 do
    throw <| IO.userError "incorrect dependency wiring"
  unless ctx.service.label == "lentil" do
    throw <| IO.userError "structure default was not preserved"
  let service ← wire Service
  unless service.repo.config.value == 99 do
    throw <| IO.userError "wire failed"
  let prototype ← Bean.make (α := Service)
  unless prototype.repo.config.value == 99 do
    throw <| IO.userError "ordinary Bean.make failed"
  let derivedDefault ← Bean.make (α := DerivedDefault)
  unless derivedDefault.config.value == 99 && derivedDefault.mirror.value == 99 do
    throw <| IO.userError "Bean.make did not instantiate a dependent structure default"
  unless ctx.earlyConsumer.dependency.value == 123 do
    throw <| IO.userError "context construction depended on registration order"
  unless ctx.foobarConfig.qux == "from-environment" do
    throw <| IO.userError "configuration bean did not read its environment"
  unless ctx.foobarConfig.baz == 8 && ctx.foobarConfig.maxRetries == 3 do
    throw <| IO.userError "configuration bean did not preserve structure defaults"
  let loaded ← loadConfig FoobarConfig
  unless loaded.qux == "from-environment" do
    throw <| IO.userError "generated EnvPrefix instance did not support loadConfig"
  let direct ← Bean.make (α := FoobarConfig)
  unless direct.qux == "from-environment" do
    throw <| IO.userError "configuration Bean.make failed"
  unless EnvPrefix.envPrefix (α := PriorityConfig) == "high" do
    throw <| IO.userError "configuration prefix was not preserved literally"
  unless (← selectedConfig).value == 11 do
    throw <| IO.userError "priority 1200 configuration lost to priority 1100"
  let priorityConfig ← wire PriorityConfig
  unless priorityConfig.value == 99 do
    throw <| IO.userError "configuration bean did not follow Lentil priority rules"
  ctx.leftBranch.shared.set 73
  unless (← ctx.rightBranch.shared.get) == 73 do
    throw <| IO.userError "the application context did not share a diamond dependency"

@[lentil] def cycle (self : Tag 6) : Tag 6 := self

/-- error: [lentil] dependency cycle while resolving Tag 6 -/
#guard_msgs in
validate_beans
