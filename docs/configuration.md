# Environment configuration

The `Config.Config` module maps environment variables into Lean structures.
It is a standalone package with no dependency on Lentil. Lentil's
`@[lentil_config]` attribute composes that decoder with bean registration.

## Standalone decoding

Derive `EnvConfig.FromEnv`, define the exact prefix for the structure, and call
`loadConfig`:

```lean
import Config.Config

open EnvConfig

structure ServerConfig where
  host : String
  port : Nat := 8080
  requestTimeoutMs : Nat := 5000
  deriving FromEnv

instance : EnvPrefix ServerConfig := ⟨"SERVER_"⟩

def readServerConfig : IO ServerConfig := loadConfig ServerConfig
```

This example reads `SERVER_HOST`, `SERVER_PORT`, and
`SERVER_REQUEST_TIMEOUT_MS`. A missing `SERVER_HOST` is an error; the other
fields retain their structure defaults when their variables are absent.

`loadConfigWith ServerConfig "TEST_"` bypasses `EnvPrefix` for one load.
`tryLoadConfig ServerConfig` returns `Except (Array String) ServerConfig`
inside `IO` instead of throwing on validation errors.

Consumers that import this package directly should depend on its public Bazel
target:

```starlark
deps = ["@lentil//lean/Config:config"]
```

## Environment names

`FromEnv` converts each Lean field name to uppercase and inserts an underscore
before an uppercase character that follows a lowercase character or digit.
It then prepends the prefix literally.

| Field | Prefix | Environment variable |
| --- | --- | --- |
| `host` | `SERVER_` | `SERVER_HOST` |
| `requestTimeoutMs` | `SERVER_` | `SERVER_REQUEST_TIMEOUT_MS` |
| `apiURL` | `SERVER_` | `SERVER_API_URL` |

No separator is added automatically. Use `"SERVER_"` when an underscore is
part of the desired name, or another exact string when it is not. The decoder
reads that one exact environment name; it does not try relaxed spellings,
command-line arguments, or configuration files.

Nested structures extend the parent field name with an underscore:

```lean
structure DatabaseConfig where
  host : String
  port : Nat := 5432
  deriving FromEnv

structure ServiceConfig where
  database : DatabaseConfig
  workers : Nat
  deriving FromEnv

instance : EnvPrefix ServiceConfig := ⟨"APP_"⟩
```

The resulting names are `APP_DATABASE_HOST`, `APP_DATABASE_PORT`, and
`APP_WORKERS`.

## Built-in values

`EnvValue` supplies the scalar parser used for a present environment variable.
The built-in instances are:

| Lean type | Behavior |
| --- | --- |
| `String` | Preserves the value exactly, including whitespace. |
| `Nat` | Trims surrounding whitespace and accepts a natural number. |
| `Int` | Trims surrounding whitespace and accepts a signed integer. |
| `Bool` | Trims and compares case-insensitively; accepts `true`, `1`, `yes`, `on`, `false`, `0`, `no`, and `off`. |
| `System.FilePath` | Preserves the path string exactly. |
| `Array α` | Splits on commas, trims elements, drops blank elements, and parses each remaining element with `EnvValue α`. |
| `List α` | Uses the same comma-separated behavior as `Array α`. |

An empty or all-blank collection value decodes to an empty collection. A
present empty `String` remains an empty string.

`Option α` is field-level behavior when `EnvValue α` exists: a missing
variable becomes `none`, while a present variable is parsed and wrapped in
`some`.

## Required fields, defaults, and nesting

For a normal scalar or collection field:

- a missing variable is an error when the structure field has no default;
- a missing variable selects the Lean structure default when one exists; and
- a present but invalid variable is an error even when the field has a default.

Independent field errors accumulate in declaration order. Nested structures
also accumulate errors from their fields.

If a nested field has a default, the loader uses that whole value when all
the child's environment variables are absent. This also applies when the
child could be built entirely from its own defaults. Any supplied key, even
an empty string or a key several levels deep, triggers normal child validation.

For example, give `ServiceConfig.database` the default
`{ host := "localhost", port := 6432 }`. With both database variables absent,
the service uses that value. Setting only `APP_DATABASE_HOST` selects the
supplied host and the child's default port of `5432`. Setting only
`APP_DATABASE_PORT=bad` reports both the missing host and the invalid port.

`FromEnv` uses the elaborated Lean default, including explicit instance
arguments. For example, `port : Nat := @default Nat ⟨8080⟩` yields `8080` when
the key is absent. Defaults must be self-contained because the loader validates
fields independently. A default that refers to an earlier field is rejected.

## Errors

`loadConfig` and `loadConfigWith` throw one `IO.userError` containing every
independent validation failure:

```text
configuration error:
  • APP_PORT: expected a natural number
  • APP_PUBLIC_URL: required variable is not set
```

Use `tryLoadConfig` when the application needs to inspect the array of messages
without throwing. Custom parsers should return a short reason without the
environment key; the loader prefixes it with the key.

Built-in parse errors omit the raw invalid value. Custom `EnvValue` parsers
control their own message text, so parsers for secrets should not include the
input value in an error.

## Custom values and fields

Implement `EnvValue` for an application type when one string maps to one
value:

```lean
inductive LogLevel where
  | debug
  | info
  | warn

instance : EnvValue LogLevel where
  parse
    | "debug" => .ok .debug
    | "info" => .ok .info
    | "warn" => .ok .warn
    | _ => .error "expected debug, info, or warn"
```

Collections and optional fields then reuse that parser automatically.

Implement `EnvField` when reading a field requires different lookup, missing,
or default behavior. Implement `FromEnv` directly when a whole type cannot be
described by the structure derivation. These are ordinary typeclasses, so
instance priority determines how an application-specific implementation
interacts with the built-ins.

Calls to `readValue` and derived loaders on the same thread automatically
contribute to a nested default decision. Once a call finds a supplied key,
later missing keys cannot undo that observation.

For custom lookups such as direct calls to `IO.getEnv` or work on another
thread, use `EnvField.tracked` or `FromEnv.tracked` to return an `EnvRead` with
a `present` flag and a validation `result`. Set `present` whenever any consumed
key exists, even if decoding fails. The loader treats an untracked custom
result as present, so a parent default cannot hide a custom validation error.

Record updates such as `{ inst with ofEnv := load }` and
`{ inst with read := readField }` also apply to nested reads. An override
that supplies no presence information follows the same rule as any other
untracked loader.

## Lentil integration

`@[lentil_config]` is the concise form for a configuration structure that is
also a bean:

```lean
import Lentil

open Lentil EnvConfig

@[lentil_config "APP_"]
structure AppConfig where
  port : Nat := 8080
  publicUrl : String
```

The attribute:

1. derives `FromEnv AppConfig`;
2. defines `EnvPrefix AppConfig` with the literal `"APP_"` argument; and
3. registers a compiled, effectful `Bean AppConfig` that loads the environment.

The same value type is then available through `loadConfig AppConfig`,
`wire AppConfig`, `Bean.make`, or a generated context. The load happens each
time a construction plan is run; it is not performed during elaboration.

Put the prefix only in the attribute: it already supplies the `EnvPrefix`
instance. If another instance is visible when the attribute expands,
registration is rejected; defining a duplicate later is unsupported. An
optional trailing priority participates in normal Lentil provider selection:

```lean
@[lentil_config "APP_" high]
structure AppConfig where
  port : Nat := 8080
```

## Derivation restrictions

Both `deriving FromEnv` and `@[lentil_config]` currently require a
non-parameterized, non-universe-polymorphic structure. Structures using
`extends` are not supported; represent the parent configuration as a named
field to get nested environment names. As noted above, structure defaults may
not depend on earlier fields.
