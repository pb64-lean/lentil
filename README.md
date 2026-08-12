# Lentil

Lentil is a compile-time dependency-injection framework for Lean 4. Bean
recipes are registered with `@[lentil]`; Lean's typeclass resolver proves that
their dependencies are constructible, while `make_context` emits an ordinary
structure and a singleton-sharing `IO` construction plan.

```lean
import Lentil

open Lentil

structure Config where port : Nat
structure Server where config : Config

@[lentil] def config : IO Config := pure ⟨8080⟩
@[lentil] def server (cfg : Config) : Server := ⟨cfg⟩

make_context AppContext

def main : IO Unit := do
  let ctx ← AppContext.build
  IO.println ctx.server.config.port
```

The same attribute can annotate a structure. Non-defaulted fields are injected
and defaulted fields retain their defaults:

```lean
@[lentil]
structure Service where
  server : Server
  label : String := "production"
```

Environment-backed configuration structures use `lentil_config`. The
annotation replaces both `deriving FromEnv` and a separate `EnvPrefix`
instance:

```lean
open EnvConfig

@[lentil_config "APP_"]
structure AppConfig where
  port : Nat := 8080
  publicUrl : String

#synth FromEnv AppConfig
#synth EnvPrefix AppConfig
#synth Bean AppConfig
```

The string is the exact prefix consumed by `Config.Config`, including any
trailing underscore. The attribute derives the existing environment decoder,
generates the prefix instance used by `loadConfig`, and registers a compiled
zero-argument `IO AppConfig` loader as an effectful bean. Consequently the
same value can be obtained with `loadConfig AppConfig`, `wire AppConfig`,
`Bean.make`, or a generated context. Use `@[lentil_config "APP_" high]` or a
numeric priority to participate in ordinary Lentil bean selection.

`Config.Config` remains an independent lower-level package; only Lentil's
elaboration layer depends on and composes it.

Use `@[lentil high]` or `@[lentil 2000]` for an intentional
override. Equal highest priorities are rejected as ambiguous. `wire T` builds
only the dependency closure of `T`; direct `Bean.make` has prototype semantics.
`validate_beans` checks a registry without generating a context, and
`#bean_graph` prints its dependency edges. Generated contexts also receive
`Has Context BeanType` accessor instances.

Registrations live in a persistent environment extension, so a composition
root sees exactly the beans in its transitive import closure. An application
can use a small imports-only module as its component-scan shim.

## Build

```sh
bazel build //...
bazel test //...
```

The implementation is intentionally restricted to closed, monomorphic
`Type 0` recipes and `IO` effects. Cycles are compile-time errors; a function
or `Thunk` dependency is the explicit escape hatch when laziness is intended.
