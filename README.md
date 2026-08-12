# lentil

A Lean 4 library built with Bazel and [`rules_lean`](../rules_lean).

```sh
bazel build //...
bazel test //...
```

Library code lives under `lean/Lentil`. Add source files to the `lentil`
target in `lean/BUILD.bazel` and import them from `lean/Lentil.lean` when they
belong to the public module surface.
