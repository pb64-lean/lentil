import Lentil
import Config.Config
import Test.LentilConfigFixture

open Lentil
open EnvConfig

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
@[lentil 1300]
def priorityOverride : PriorityConfig := ⟨99⟩

validate_beans
make_context TestContext

#synth Bean Service
#synth Has TestContext Service
#synth Has TestContext FoobarConfig

def main : IO Unit := do
  let ctx ← TestContext.build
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
  let priorityConfig ← wire PriorityConfig
  unless priorityConfig.value == 99 do
    throw <| IO.userError "configuration bean did not follow Lentil priority rules"
  ctx.leftBranch.shared.set 73
  unless (← ctx.rightBranch.shared.get) == 73 do
    throw <| IO.userError "the application context did not share a diamond dependency"
