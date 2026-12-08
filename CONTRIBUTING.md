# Contributing to Lentil

Thank you for helping improve Lentil. The project is pre-release, so a change
may refine both the implementation and public API, but compatibility and
migration consequences should be made explicit.

Participation is governed by the [Code of Conduct](CODE_OF_CONDUCT.md).
Security-sensitive reports belong in the private channel described in
[SECURITY.md](SECURITY.md), not a public issue.

## Development setup

The repository builds standalone; no sibling checkout is required. Install
Bazelisk, or Bazel 8.5.0 as selected by [`.bazelversion`](.bazelversion), and
Nix. For editor support, also install the Lean toolchain named by
[`lean-toolchain`](lean-toolchain). Bazel obtains its own Nix-backed Lean
toolchain through `rules_lean`.

Run the authoritative checks from the repository root:

```sh
bazel build //...
bazel test //...
```

Changes to module metadata, toolchain ownership, public Bazel labels, or the
import facade must also pass the separately rooted consumer fixture (excluded
from the parent workspace by `.bazelignore`):

```sh
(cd integration/downstream && bazel test //... --lockfile_mode=error)
```

Lake provides the editor project model and useful local feedback:

```sh
lake build lentil_test config_test
```

A passing Lake build does not replace Bazel validation. Bazel defines the
release-shaped dependency graph, target boundaries, test environment, and
toolchain used by the project.

After changing module metadata or an extension dependency, refresh and
verify the lockfile for each affected Bazel root. A toolchain upgrade
affects both roots. Review the resulting diffs with the pin change.

```sh
bazel mod graph --lockfile_mode=update
bazel mod graph --lockfile_mode=error
bazel build //... --lockfile_mode=error
bazel test //... --lockfile_mode=error
(cd integration/downstream && bazel mod graph --lockfile_mode=update)
(cd integration/downstream && bazel mod graph --lockfile_mode=error)
```

## Change guidelines

- Add focused tests for elaborator behavior, generated declarations,
  dependency planning, configuration decoding, and diagnostics.
- Follow the repository's test-placement conventions. Extend
  `lean/LentilTest.lean` for Lentil integration behavior and
  `lean/Test/ConfigTest.lean` for the independent configuration package; keep
  shared fixtures under `lean/Test/`. New source families should have their
  own Bazel package and an evidently associated neighboring test or `Test/`
  subdirectory.
- Preserve the package boundary: `lean/Config` must not depend on Lentil.
  Lentil's elaboration layer may depend on and compose the standalone
  configuration package.
- Keep Bazel dependencies aligned with Lean imports. A parent Bazel package
  should depend on a child package's library target rather than compiling the
  child's sources itself.
- Add a negative test when changing rejection behavior such as missing beans,
  cycles, ambiguous priorities, unsupported structure forms, or duplicate
  registration.
- Update the README and changelog when changing an attribute, command,
  generated API, environment-variable convention, supported field type, or
  observable diagnostic.
- Keep public examples executable and use the standard Lean priority syntax
  accepted by `@[lentil ...]` and `@[lentil_config "..."]`.

Prefer small commits that leave both build systems green. A pull request should
explain the contract being changed, any compatibility implications, and which
checks establish the new behavior.

## Licensing

By contributing, you agree that your contributions are licensed under the
[Apache License 2.0](LICENSE).
