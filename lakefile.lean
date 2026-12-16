import Lake
open Lake DSL

/-!
Lake provides the editor project model and a developer build. Bazel remains
the authoritative release and test build.
-/

package «lentil» where
  version := v!"0.1.0"
  description := "Compile-time dependency injection for Lean 4"
  keywords := #["dependency-injection", "metaprogramming", "bazel"]
  homepage := "https://github.com/pb64-lean/lentil"
  license := "Apache-2.0"

@[default_target]
lean_lib «Lentil» where
  srcDir := "lean"
  roots := #[`Lentil]

lean_exe «lentil_test» where
  srcDir := "lean"
  root := `LentilTest

lean_lib «LentilTestFixtures» where
  srcDir := "lean"
  roots := #[`Test.LentilConfigFixture, `Test.SharedFactory,
    `Test.OrdinaryRegistration, `Test.ManagedRegistration]

lean_lib «Config» where
  srcDir := "lean"
  roots := #[`Config.Config]

lean_exe «config_test» where
  srcDir := "lean"
  root := `Test.ConfigTest

lean_exe «managed_test» where
  srcDir := "lean"
  root := `Test.ManagedTest

lean_exe «acquire_close_test» where
  srcDir := "lean"
  root := `Lentil.ManagedTest

target signalActions pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "lean" / "Lentil" / "signal_actions.c")
  buildLeanO (pkg.buildDir / "signal_actions.o") src

lean_lib «LentilSignals» where
  srcDir := "lean"
  roots := #[`Lentil.Signals]
  moreLinkObjs := #[signalActions]

lean_exe «signal_fixture» where
  srcDir := "lean"
  root := `Test.SignalFixture
