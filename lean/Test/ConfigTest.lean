import Config.Config

open EnvConfig

def expectEq [BEq α] [Repr α] (actual expected : α) (label : String) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

/-! The introductory case: one required value and two structure defaults. -/
structure FoobarConfig where
  baz : Nat := 8
  qux : String
  maxRetries : Nat := 3
  deriving FromEnv

instance : EnvPrefix FoobarConfig := ⟨"FOOBAR_"⟩

structure ExplicitDefaultConfig where
  port : Nat := @default Nat ⟨8080⟩
  deriving FromEnv

def testDefaultsAndPrefix : IO Unit := do
  let cfg ← loadConfig FoobarConfig
  expectEq cfg.qux "from-environment" "required string"
  expectEq cfg.baz 8 "first default"
  expectEq cfg.maxRetries 3 "camel-case default"
  let explicit ← loadConfigWith ExplicitDefaultConfig "CONFIG_TEST_ABSENT_"
  expectEq explicit.port 8080 "default preserves the explicit Inhabited instance"

def testOverridesAndCustomPrefix : IO Unit := do
  let cfg ← loadConfigWith FoobarConfig "OVERRIDE_"
  expectEq cfg.qux "overridden" "custom prefix"
  expectEq cfg.baz 21 "trimmed natural-number override"
  expectEq cfg.maxRetries 0 "maxRetries maps to MAX_RETRIES"

/-! Built-in scalar, collection, optional, and path decoders. -/
structure RichConfig where
  enabled : Bool
  offset : Int
  ports : Array Nat
  flags : List Bool
  note : Option String
  missing : Option Nat
  stateDir : System.FilePath
  empty : Array Nat
  deriving FromEnv

instance : EnvPrefix RichConfig := ⟨"RICH_"⟩

def testBuiltInValues : IO Unit := do
  let cfg ← loadConfig RichConfig
  expectEq cfg.enabled true "case-insensitive boolean"
  expectEq cfg.offset (-42) "signed integer"
  expectEq cfg.ports #[80, 443, 8080] "trimmed array with blank entry"
  expectEq cfg.flags [true, false, true, false] "boolean list aliases"
  expectEq cfg.note (some "  preserve whitespace  ") "present optional string"
  expectEq cfg.missing none "missing optional value"
  expectEq cfg.stateDir.toString "/var/lib/acme widgets" "file path"
  expectEq cfg.empty #[] "empty comma-separated array"

/-! Nested structures recursively extend the field name with an underscore. -/
structure DatabaseConfig where
  host : String
  port : Nat := 5432
  deriving FromEnv

structure ServiceConfig where
  database : DatabaseConfig
  workers : Nat
  deriving FromEnv

instance : EnvPrefix ServiceConfig := ⟨"NESTED_"⟩

def testNestedConfig : IO Unit := do
  let cfg ← loadConfig ServiceConfig
  expectEq cfg.database.host "db.internal" "nested required field"
  expectEq cfg.database.port 5432 "nested default"
  expectEq cfg.workers 6 "sibling field"

structure DefaultDatabase where
  host : String := "localhost"
  port : Nat := 5432
  note : Option String
  deriving FromEnv

structure DefaultService where
  database : DefaultDatabase := { host := "fallback", port := 6432, note := some "parent" }
  deriving FromEnv

structure DefaultDeployment where
  nested : DefaultService := { database := { host := "outer", note := none } }
  deriving FromEnv

structure BackupConfig where
  backup : DatabaseConfig := { host := "fallback" }
  enabled : Bool := true
  deriving FromEnv

instance : EnvPrefix BackupConfig := ⟨"BROKEN_"⟩

structure CustomChild where
  value : String

instance : FromEnv CustomChild := ⟨fun pfx => pure (.errors #[pfx ++ "VALUE: custom error"])⟩

private def readNested [FromEnv α] (key : String) (dflt : α) : IO (Validated α) :=
  EnvField.readWithDefault key dflt

def testNestedDefaults : IO Unit := do
  let generic ← (← readNested "CONFIG_TEST_ABSENT" (DefaultDatabase.mk "parent" 6432 none)).toIO
  expectEq generic.host "parent" "generic loader retains presence information"
  let backup ← loadConfigWith BackupConfig "CONFIG_TEST_ABSENT_"
  expectEq backup.backup.host "fallback" "absent required child uses parent default"
  let absent ← loadConfigWith DefaultService "CONFIG_TEST_ABSENT_"
  expectEq absent.database.host "fallback" "parent default overrides child defaults"
  expectEq absent.database.note (some "parent") "missing optional field counts as absent"
  let outer ← loadConfigWith DefaultDeployment "CONFIG_TEST_ABSENT_"
  expectEq outer.nested.database.host "outer" "nested defaults do not count as supplied keys"
  let supplied ← loadConfigWith DefaultDeployment ""
  expectEq supplied.nested.database.host "db.internal" "grandchild key overrides both defaults"
  expectEq supplied.nested.database.port 5432 "supplied child uses its own remaining defaults"
  match ← tryLoadConfig BackupConfig with
  | .ok _ => throw (IO.userError "invalid nested config unexpectedly loaded")
  | .error errors =>
    expectEq errors.toList [
      "BROKEN_BACKUP_HOST: required variable is not set",
      "BROKEN_BACKUP_PORT: expected a natural number",
      "BROKEN_ENABLED: expected a boolean",
    ] "supplied invalid child and missing sibling errors survive a parent default"
  let .errors errors ← readNested "CUSTOM" (CustomChild.mk "fallback")
    | throw (IO.userError "custom loader error unexpectedly ignored")
  expectEq errors #["CUSTOM_VALUE: custom error"] "untracked custom loader"

/-! Updating a tracked instance must also replace the method used by nested loaders. -/
example (inst : FromEnv α) : String → IO (Validated α) := @FromEnv.ofEnv _ inst
example (inst : EnvField α) : String → IO (Validated α) := @EnvField.read _ inst
example (inst : EnvField α) : String → α → IO (Validated α) := @EnvField.readWithDefault _ inst

@[instance_reducible] private def copyLoader (i j : FromEnv α) : FromEnv α :=
  { i with ofEnv := @FromEnv.ofEnv α j }

example (i j : EnvField α) : EnvField α :=
  { i with read := @EnvField.read α j, readWithDefault := @EnvField.readWithDefault α j }

def testLoaderUpdates : IO Unit := do
  let inst : FromEnv DatabaseConfig := inferInstance
  let custom := { inst with ofEnv := fun pfx => pure (.ok { host := pfx }) }
  let _ : FromEnv DatabaseConfig := copyLoader inst custom
  let loaded ← (← readNested "CONFIG_TEST_ABSENT" (DatabaseConfig.mk "fallback" 0)).toIO
  expectEq loaded.host "CONFIG_TEST_ABSENT_" "updated ofEnv overrides derived loader"
  let inst : EnvField Nat := inferInstance
  let _ : EnvField Nat := { inst with read := fun _ => pure (.ok 42) }
  let field ← EnvField.readTracked (α := Nat) "CONFIG_TEST_ABSENT" none
  expectEq (← field.result.toIO) 42 "updated read overrides built-in loader"
  expectEq field.present true "updated read counts as present"
  let _ : EnvField Nat := { inst with readWithDefault := fun _ n => pure (.ok (n + 1)) }
  let field ← EnvField.readTracked "CONFIG_TEST_ABSENT" (some 99)
  expectEq (← field.result.toIO) 100 "updated readWithDefault overrides built-in loader"

def testRepeatedLoader : IO Unit := do
  let ⟨load⟩ := (inferInstance : FromEnv DefaultDatabase)
  let _ : FromEnv DefaultDatabase := ⟨fun pfx => do
    let first ← load pfx
    let _ ← load "CONFIG_TEST_ABSENT_"
    return first⟩
  let fallback := DefaultDatabase.mk "fallback" 6432 none
  let missing ← (← readNested "CONFIG_TEST_ABSENT" fallback).toIO
  expectEq missing.host "fallback" "both reads absent use parent default"
  let supplied ← (← readNested "NESTED_DATABASE" fallback).toIO
  expectEq supplied.host "db.internal" "later missing keys preserve supplied child"
  let .errors errors ← readNested "BROKEN_BACKUP" fallback
    | throw (IO.userError "later missing keys masked an invalid child")
  expectEq errors #["BROKEN_BACKUP_PORT: expected a natural number"]
    "later missing keys preserve invalid child"

/-! Applications can extend EnvValue for domain-specific field types. -/
inductive LogLevel where
  | debug
  | info
  | warn
  deriving BEq, Repr

instance : EnvValue LogLevel where
  parse
    | "debug" => .ok .debug
    | "info" => .ok .info
    | "warn" => .ok .warn
    | value => .error s!"expected debug, info, or warn, got {repr value}"

structure CustomConfig where
  logLevel : LogLevel
  labels : Array String
  deriving FromEnv

instance : EnvPrefix CustomConfig := ⟨"CUSTOM_"⟩

def testCustomValue : IO Unit := do
  let cfg ← loadConfig CustomConfig
  expectEq cfg.logLevel .warn "custom EnvValue"
  expectEq cfg.labels #["api", "worker", "scheduler"] "custom config collection"

/-! Independent field failures accumulate in declaration order. -/
structure BrokenConfig where
  count : Nat := 10
  enabled : Bool
  name : String
  backupPort : Nat := 9000
  deriving FromEnv

instance : EnvPrefix BrokenConfig := ⟨"BROKEN_"⟩

def testAccumulatedErrors : IO Unit := do
  match ← tryLoadConfig BrokenConfig with
  | .ok _ => throw (IO.userError "broken config unexpectedly loaded")
  | .error errors =>
    expectEq errors.toList [
      "BROKEN_COUNT: expected a natural number",
      "BROKEN_ENABLED: expected a boolean",
      "BROKEN_NAME: required variable is not set",
      "BROKEN_BACKUP_PORT: expected a natural number",
    ] "accumulated errors"

structure RequiredConfig where
  value : String
  count : Nat
  deriving FromEnv

def testThrowingLoader : IO Unit := do
  let caught ← try
    let _ ← loadConfigWith RequiredConfig "CONFIG_TEST_ABSENT_"
    pure (none : Option String)
  catch error =>
    pure (some (toString error))
  expectEq caught (some <|
    "configuration error:\n" ++
    "  • CONFIG_TEST_ABSENT_VALUE: required variable is not set\n" ++
    "  • CONFIG_TEST_ABSENT_COUNT: required variable is not set")
    "loadConfigWith exception"

def main : IO Unit := do
  testDefaultsAndPrefix
  testOverridesAndCustomPrefix
  testBuiltInValues
  testNestedConfig
  testNestedDefaults
  testLoaderUpdates
  testRepeatedLoader
  testCustomValue
  testAccumulatedErrors
  testThrowingLoader
  IO.println "config loading: all cases passed"
