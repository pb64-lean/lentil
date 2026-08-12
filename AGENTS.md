# Repository guidance

Lentil is a Lean 4 library built and tested with Bazel. Keep changes suitable
for a public Apache-2.0 project: avoid machine-specific paths, private service
references, credentials, and undocumented dependencies.

## Layout and dependency direction

- `lean/Lentil.lean` is the public facade.
- `lean/Lentil/` contains the dependency-injection implementation.
- `lean/Config/` is the standalone environment-configuration package. It must
  not import or depend on Lentil; the allowed dependency direction is Lentil to
  Config.
- `lean/Test/` contains cross-package tests and shared test fixtures. Code used
  only by tests belongs there, not in a production library target.
- Each Lean source directory owns its `BUILD.bazel`. Parent packages depend on
  child targets instead of compiling a child's sources directly.

For a test tied to one source file, prefer a neighboring `FooTest.lean` in the
same Bazel package. Put cross-package, integration, and shared-fixture tests in
`lean/Test/`. Keep Bazel targets and Lake declarations aligned when files move.

## Builds and dependency metadata

Bazel is the authoritative build and test system. The root `lakefile.lean`
exists for editors, the Lean language server, and a convenient developer build;
do not make release correctness depend on Lake-only behavior.

Run these checks before handing off a change:

```bash
bazel build //...
bazel test //...
lake build lentil_test config_test
(cd integration/downstream && bazel test //... --lockfile_mode=error)
```

The downstream fixture is a separate Bazel root and is intentionally excluded
from the parent workspace. Run it for changes to module metadata, toolchain
ownership, public Bazel labels, or the `Lentil` import facade.

When `MODULE.bazel`, a module dependency, or a toolchain pin changes, refresh
and verify the lockfile explicitly:

```bash
bazel mod graph --lockfile_mode=update
bazel mod graph --lockfile_mode=error
```

Review `MODULE.bazel.lock` with the source change and commit it when it changes.
Do not commit Bazel output trees, `.lake/`, editor state, or generated artifacts
unless a target intentionally owns that generated source.

## Change discipline

- Inspect the existing worktree and preserve unrelated user changes.
- Update tests and public documentation with behavior or API changes.
- Keep production packages independent of test targets and fixtures.
- Make cohesive checkpoint commits after the relevant checks pass. Do not fold
  unrelated work into the same commit or rewrite commits that are not yours.
