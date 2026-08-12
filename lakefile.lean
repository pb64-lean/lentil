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

@[default_target]
lean_lib «Lentil» where
  srcDir := "lean"
  roots := #[`Lentil]

lean_exe «lentil_test» where
  srcDir := "lean"
  root := `Test.LentilTest
