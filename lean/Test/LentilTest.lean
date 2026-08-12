import Lentil

open Lentil

structure Config where value : Nat
structure Repo where config : Config
structure NumericPriority where value : Nat

@[lentil] def config : IO Config := pure ⟨41⟩
@[lentil high] def testConfig : Config := ⟨99⟩
@[lentil 1500] def numericPriority : NumericPriority := ⟨1500⟩
@[lentil] def repo (cfg : Config) : Repo := ⟨cfg⟩

structure LeftBranch where shared : IO.Ref Nat
structure RightBranch where shared : IO.Ref Nat

@[lentil] def shared : IO (IO.Ref Nat) := IO.mkRef 0
@[lentil] def leftBranch (ref : IO.Ref Nat) : LeftBranch := ⟨ref⟩
@[lentil] def rightBranch (ref : IO.Ref Nat) : RightBranch := ⟨ref⟩

@[lentil]
structure Service where
  repo : Repo
  label : String := "lentil"

validate_beans
make_context TestContext

#synth Bean Service
#synth Has TestContext Service

def main : IO Unit := do
  let ctx ← TestContext.build
  unless ctx.service.repo.config.value == 99 do
    throw <| IO.userError "incorrect dependency wiring"
  unless ctx.service.label == "lentil" do
    throw <| IO.userError "structure default was not preserved"
  let service ← wire Service
  unless service.repo.config.value == 99 do
    throw <| IO.userError "wire failed"
  ctx.leftBranch.shared.set 73
  unless (← ctx.rightBranch.shared.get) == 73 do
    throw <| IO.userError "the application context did not share a diamond dependency"
