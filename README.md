# Lentil

[![CI](https://github.com/pb64-lean/lentil/actions/workflows/ci.yml/badge.svg)](https://github.com/pb64-lean/lentil/actions/workflows/ci.yml)
[![Assurance](https://github.com/pb64-lean/lentil/actions/workflows/assurance.yml/badge.svg)](https://github.com/pb64-lean/lentil/actions/workflows/assurance.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

Lentil is a compile-time dependency-injection library for Lean 4. Definitions
and structures register construction recipes with `@[lentil]`; composition
commands check the resulting dependency graph during elaboration and generate
ordinary Lean construction code.

> [!IMPORTANT]
> Lentil is pre-release software. The `0.1.0` module version is a development
> coordinate, not a compatibility promise, and public APIs may change before
> the first release.

```lean
import Lentil

open Lentil

structure Config where
  port : Nat

structure Server where
  config : Config

@[lentil] def config : IO Config := pure ⟨8080⟩
@[lentil] def server (config : Config) : Server := ⟨config⟩

@[lentil]
structure Service where
  server : Server
  label : String := "production"

make_context AppContext

def main : IO Unit := do
  let context ← AppContext.build
  IO.println s!"{context.service.label}: {context.service.server.config.port}"
```

## Current scope

The implemented surface includes:

- definition recipes returning a value or `IO` action, with named explicit
  parameters treated as bean dependencies;
- zero-parameter structures whose non-defaulted fields are dependencies and
  whose defaulted fields retain their Lean defaults;
- priority-based provider selection, dependency-cycle detection, and missing
  or ambiguous provider diagnostics;
- closure-scoped construction with `wire`, whole-registry generated contexts,
  prototype construction through `Bean.make`, and typed context access through
  `Has`;
- persistent registration metadata across transitive imports, plus
  `validate_beans` and `#bean_graph` composition-root checks; and
- environment-backed configuration beans through `@[lentil_config "PREFIX_"]`;
- optional managed resource composition with rollback, phased cleanup, retained
  tasks, joined close, and separate readiness/liveness state.

Recipes are currently restricted to closed, monomorphic `Type 0` values and
plain or `IO` results. Parameterized structures, universe-polymorphic recipes,
request/session scopes and runtime graph mutation are out
of scope. Lentil generates and typechecks code, but it does not prove semantic
properties of a recipe or of the runtime resources it constructs.

## Prerequisites

- Bazel or Bazelisk using [`.bazelversion`](.bazelversion) (currently Bazel
  8.5);
- Nix, used by the repository's `rules_lean` toolchain; and
- Lean 4.35.0 for Lake builds and editor support, as pinned in
  [`lean-toolchain`](lean-toolchain).

Bazel is the authoritative build and test interface. The Lake project mirrors
the source layout for editor tooling and direct developer builds.

Install the editor toolchain with Elan from the repository root:

```sh
elan toolchain install "$(cat lean-toolchain)"
```

## Build from a checkout

```sh
bazel build //...
bazel test //...
lake build
```

## Managed applications

Ordinary `wire`, `Bean.make`, and `make_context` remain construction-only.
Use `@[lentil_managed]` on a definition returning `IO (Resource T)` to transfer
cleanup obligations to a generated application owner:

```lean
@[lentil_managed] def database (config : Config) : IO (Resource Database) := do
  let db ← Database.connect config
  return { value := db, hooks := { release := db.close } }

@[lentil_managed] def listener (db : Database) : IO (Resource Listener) := do
  let listener ← Listener.start db
  return { value := listener, hooks := {
    quiesce := listener.stopAdmission
    drain := listener.join
    release := listener.release } }

make_managed_context AppContext

def run : IO Unit := do
  let app ← AppContext.build
  app.use fun context => do
    app.scope.markReady
    context.listener.waitForShutdown
```

The example resource types and methods are application-defined. For a managed
provider, generated fields and `Has` expose the underlying `T`. An ordinary
provider returning `Resource T` exposes the whole handle. Plain recipes may
depend on managed ones in this plan. Managed recipes have no `Bean` instance,
and unmanaged plans reject a managed dependency closure.

**Every provider returning a `Resource T` must supply independent ownership.**
Never return the same unguarded handle from two providers. If separate imports
register one factory with `@[lentil]` and `@[lentil_managed]`, a managed context
calls it twice and registers both results, even when the values and hooks are
identical. After a successful build the caller owns the ordinary `Resource T`
and the application owns the managed acquisition. On failure both roll back.

To share a resource, register it once with `@[lentil_managed]` and inject its
value `T` into other providers. If several providers must return a cached
handle, guard its hooks **once, before sharing it**.

```lean
def guardForCache (handle : Resource α) : IO (Resource α) := do
  return { handle with hooks := ← handle.hooks.once }
```

All aliases must use the same guarded hooks. `ResourceHooks.once` runs each
phase at most once. Concurrent callers wait for that phase and receive the
same result, including failures. A failed guarded drain therefore stays failed
on `resumeClose`. Use a single managed owner when a drain needs retries.
Guarding cleanup does not extend a handle's lifetime beyond the first release.

`ResourceHooks` has exactly three fields and supports `let ⟨q, d, r⟩ := hooks`.
A managed provider using `{ ordinary.hooks with release := closeNew }` registers
its own cleanup on rollback and normal close.

To transfer an ordinary handle after a successful build, call
`app.scope.tryAdopt "name" handle`. The result settles ownership atomically
even if `close` races with adoption. On `true`, the scope owns cleanup. On
`false`, you still own the handle and must release it. Each cleanup phase
runs in **last-in, first-out (LIFO) order**, so the adopted handle's hooks run
before those of earlier registrations. Only adopt handles with no existing
managed dependents.
If other managed resources need the handle, register its provider directly
with `@[lentil_managed]` and inject its value.

Construction is dependency-first and singleton-sharing. Failed construction
rolls back both ordinary `Resource T` values and managed resources in the same
plan, including when a subsequent plain recipe fails. Each resource-producing
action must clean its own partial acquisition if it throws before returning
`Resource`. Cleanup runs **all quiesce hooks,
then all drain hooks, then all release hooks**, in reverse registration order
within every phase. Dependencies stay available through dependent drains.
Every quiesce/drain hook is attempted even after failures. If any drain fails,
all releases are withheld and the scope retains the hooks: a database must not
be closed underneath a still-running handler. `CloseReport.releasesDeferred`
makes this explicit. `Scope.resumeClose` retries drains only (joining must be
repeatable), then releases once after every drain succeeds. Release failures do
not skip other release hooks and are never retried automatically because an
underlying handle may already have been consumed. `CloseReport` names each
resource, phase, and error. `Application.use` preserves body/cleanup failures.

Generated `AppContext.tryBuild` and the runtime `tryBuildManaged` return
`Except BuildFailure (Application T)`. A failure retains its primary error,
cleanup report, and scope for explicit recovery if rollback cannot drain.
The build transfers ordinary resources to the caller only while the scope is
open. If close wins that race, the build joins close and returns a failure.
Use this checked API for recoverable startup. The throwing `.build` convenience
is intended for process-fatal startup; its exception cannot return ownership.

`Scope.close` is idempotent. Concurrent callers wait for one cleanup owner and
receive the same report, including errors. Closing rejects new acquisitions
before their actions run and waits for all in-flight acquisitions to settle.
If an action returns a resource during that wait, the acquisition fails and
the scope includes its hooks in the same reverse-order cleanup as every other
resource. A failed drain withholds every release until `resumeClose` succeeds.
Acquisition and cleanup callbacks run outside the mutex. They must finish
without waiting for their own scope to close.

`Scope.spawn name action stop` retains a normal Lean IO task, invokes the
cooperative stop action during quiesce, and joins the task during drain.
It reports task failures during release, once all drains have succeeded.
`stop` must actually unblock the task: cancelling a task does not interrupt
arbitrary blocking IO. No new scheduler, timeout runtime, or transport is added.

`Scope.health` starts live but not ready. Explicit `markReady` enables readiness;
close withdraws readiness before invoking hooks and liveness remains true during
cleanup. A deferred-drain failure makes liveness false and records `drainFailed`;
the hooks remain retained for recovery. Consumers map this to their health protocol.

The runtime can be imported alone as `Lentil.Managed` (`@lentil//:managed`),
without the DI elaborator or transports. Optional `Lentil.Signals`
(`@lentil//:signals`) records the first delivery of SIGINT and of SIGTERM.
The nonblocking `poll` returns `none` until a signal arrives, then returns the
signal number, preferring SIGINT when both have arrived. Both libuv listeners
stay active for repeat signals until the managed resource's release hook stops them.

On POSIX, rollback and final release stop the watchers and restore saved signal
dispositions, including inherited `SIG_IGN`, on Lean's libuv event loop. An
external `Std.Async.Signal.Waiter` can start before or after Lentil. If an
external watcher survives Lentil's final release, Lentil leaves it in place
and discards the saved disposition for that signal. If a watcher is already
active when Lentil acquires, Lentil cannot recover the preceding disposition.
In either case libuv resets the signal to `SIG_DFL` when the last watcher stops.

Acquire and release from ordinary IO because cleanup waits for the event loop.
Coordinate SIGINT and SIGTERM through Lean's waiters while Lentil is active.
Independent `sigaction` changes and other event loops do not share Lean's
synchronization. POSIX delivery can still see `SIG_DFL` in the brief interval
between libuv's reset and the system call that restores the saved disposition.
SIGTERM delivery requires POSIX and is tested on Linux.

Validation includes acquisition rollback, exact phased ordering, cleanup/body
failure preservation, concurrent acquisition/close and repeated joined close,
task failure/join tests, downstream generated contexts, and real process
SIGINT/SIGTERM delivery. Run `lake build managed_test acquire_close_test signal_fixture`
in addition to the ordinary Lake developer checks. Bazel runs the acquisition
race with `LEAN_NUM_THREADS=1`.

`Lentil.Cleanup` defines the command program interpreted by managed scopes.
The interpreter constructs an erased execution certificate from hook outcomes.
Kernel-checked theorems establish the drain barrier before every release
invocation, deferred releases after drain errors, reverse registration order,
and omission of quiesce on resumed attempts. The barrier covers execution
prefixes, including a pending hook that never finishes. These contracts concern
hook invocation and return order; each hook owns the correctness of its IO and
its resource's drainage. `//lean/Lentil:cleanup_assurance` checks the principal
theorem statements and their axiom dependencies.

## Source-checkout consumer setup

Until registry releases are published, put a Lentil checkout next to the
consuming repository and configure the consuming root module as follows:

```starlark
bazel_dep(name = "lentil", version = "0.1.0")
local_path_override(module_name = "lentil", path = "../lentil")

# Overrides declared by dependencies are not inherited by a root module.
bazel_dep(name = "rules_lean", version = "0.1.0")
archive_override(
    module_name = "rules_lean",
    integrity = "sha256-+mvsMahwFY5/WcxE89Gqskio6HCFi1XSWEZonNSISpo=",
    strip_prefix = "rules_lean-9803f8057d142ca3d652a8ba30f91cc260d05acc",
    urls = [
        "https://github.com/pb64-lean/rules_lean/archive/9803f8057d142ca3d652a8ba30f91cc260d05acc.tar.gz",
    ],
)

lean = use_extension("@rules_lean//lean:extensions.bzl", "lean")
lean.nix_toolchain(
    name = "lean4",
    attr = "lean4_upstream_std",
    nix_file = "@rules_lean//nix:toolchain.nix",
    nix_file_deps = [
        "@rules_lean//nix:default.nix",
        "@rules_lean//nix:lean-overlay.nix",
        "@rules_lean//nix:sources.json",
    ],
)
use_repo(lean, "lean4_toolchain")
register_toolchains("@lean4_toolchain//:all")
```

The consuming application owns its Lean 4.35.0 toolchain. A reusable library
such as Lentil sets `dev_dependency = True` on both `use_extension` and
`register_toolchains` to scope its toolchain to its own builds and tests.

A minimal library target is:

```starlark
load("@rules_lean//lean:defs.bzl", "lean_library")

lean_library(
    name = "app",
    srcs = ["App.lean"],
    deps = ["@lentil//:lentil"],
)
```

```lean
import Lentil

open Lentil

structure Message where
  text : String

@[lentil] def message : Message := ⟨"hello"⟩

def loadMessage : IO Message := wire Message
```

The checked-in [downstream fixture](integration/downstream) exercises this
consumer-owned dependency and toolchain boundary. For a Lake-only editor
project using the same sibling checkout, add this to its `lakefile.lean`:

```lean
require «lentil» from "../lentil"
```

## Recipes and components

Annotate a definition to register its result type. Named explicit parameters
are dependencies, and instance-implicit parameters continue to be resolved by
Lean's typeclass system. A later instance parameter can depend on an earlier
one, as in `[BEq Nat] [Ord Nat] [LawfulBEq Nat]`. `Bean.make`, `wire`, and
context builders pass both kinds of arguments in their declared order. A bean
of class type supplies explicit dependencies without shadowing the ambient
instance. Instances already part of a bean's type stay fixed. A `BEq Nat` bean
cannot change the equality used by a registered `Std.HashMap Nat Nat`.

```lean
@[lentil] def repository (config : Config) : Repository := ⟨config⟩
@[lentil] def client [HttpTransport] (config : Config) : IO Client :=
  Client.connect config
```

Annotating a structure gives it class-like constructor behavior: fields
without defaults are injected, while ordinary Lean defaults are evaluated for
defaulted fields. A default may refer to inherited fields of an injected parent
structure. In a diamond, `Bean.make`, `wire`, and generated contexts use Lean's
effective inherited defaults in dependency order, even when a default needs
a field stored later in the constructor. If defaults form a cycle, the
diagnostic lists the fields that could not be resolved.

```lean
@[lentil]
structure Service where
  repository : Repository
  displayName : String := "api"
```

Providers use Lean attribute priorities. The highest-priority provider for a
type wins; `validate_beans`, `wire`, and `make_context` reject equal highest
priorities as ambiguous.

```lean
@[lentil low] def fallbackConfig : Config := fallback
@[lentil] def normalConfig : Config := standard
@[lentil high] def productionConfig : Config := production
@[lentil 2000] def explicitPriorityConfig : Config := override
```

## Construction

`wire T` builds only the registered dependency closure of `T`. Each selected
type is constructed once within that plan, so diamond dependencies share the
same value.

```lean
def start : IO Service := wire Service
```

Every registration also generates a `Bean T` instance. Calling
`Bean.make (α := T)` uses ordinary recursive typeclass construction and has
prototype semantics: separate calls, including separate branches in a diamond,
may construct separate values.

`wire`, `validate_beans`, and `make_context` require each planned dependency to
have registry metadata from `@[lentil]` or `@[lentil_config]`. A handwritten
`Bean` instance participates in direct `Bean.make` typeclass construction, but
not in generated singleton plans.

`make_context Name` validates the effective registry and emits:

- a `Name` structure containing every selected registered bean;
- `Name.build : IO Name`, which constructs and shares the values; and
- `Has Name T` instances for typed access with `Lentil.get`.

Builders live in the context's namespace. When a macro introduces a context
name, its builders and `Has` instances use the same hygienic name. A provider
introduced by a macro uses its source name without macro scopes for the context
field, so a generated `hidden` provider is accessible as `context.hidden`.

If a field name conflicts with the context's short name, a builder, a
Lean-generated declaration, or an earlier field, Lentil adds a numeric suffix
starting at `_2`. It skips names used by other providers, so two `fetch`
recipes and a `fetch_2` recipe get `fetch`, `fetch_3`, and `fetch_2`.

```lean
make_context AppContext

def run : IO Unit := do
  let context ← AppContext.build
  let service : Service := Lentil.get context
  IO.println service.label
```

Registrations are stored in a persistent Lean environment extension. A
composition root therefore sees exactly the beans in its transitive import
closure. A small imports-only module can serve as an explicit component-scan
boundary.

Use `validate_beans` at a composition root to check its effective registry
without generating a context. `#bean_graph` logs the registry in a
Mermaid-style `flowchart TD` form for inspection.

## Environment configuration

`@[lentil_config]` combines Lentil with the independent `Config.Config`
environment decoder:

```lean
import Lentil

open Lentil EnvConfig

@[lentil_config "APP_"]
structure AppConfig where
  port : Nat := 8080
  publicUrl : String

#synth FromEnv AppConfig
#synth EnvPrefix AppConfig
#synth Bean AppConfig
```

The string argument is the exact prefix, including any desired separator. The
attribute derives `FromEnv`, creates `EnvPrefix`, and registers a zero-argument
`IO AppConfig` bean. Priorities use the same trailing syntax as ordinary beans,
for example `@[lentil_config "APP_" high]` or
`@[lentil_config "APP_" 2000]`.

`Config.Config` does not depend on Lentil and remains usable by itself with
`deriving FromEnv`, a separate `EnvPrefix` instance, and `loadConfig`. See the
[configuration reference](docs/configuration.md) for environment naming,
built-in parsers, defaults, nesting, validation, and customization.

## Development

Run both Bazel tests and the Lake build before sending a change.

- [Configuration reference](docs/configuration.md)
- [Changelog](CHANGELOG.md)
- [Contributing](CONTRIBUTING.md)
- [Code of Conduct](CODE_OF_CONDUCT.md)
- [Security](SECURITY.md)

## License

Licensed under the [Apache License 2.0](LICENSE).
