# Changelog

All notable changes will be documented in this file. The project has not yet
made a stable release; the `0.1.0` Bazel module and Lake package versions are
development coordinates.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- A persistent, import-aware compile-time registry for closed, monomorphic
  Lean bean recipes.
- `@[lentil]` registration for factory definitions and structures, including
  dependency injection into required fields and preservation of structure
  defaults.
- Compiled `Bean` instances with direct prototype construction through
  `Bean.make`.
- Singleton-sharing construction plans through `wire` and `make_context`, with
  generated `Has` accessors for context values.
- Deterministic standard Lean priorities, ambiguity and dependency-cycle
  diagnostics, `validate_beans`, and `#bean_graph` registry inspection.
- Declaration-order-independent context planning and consistent rejection of
  unregistered dependencies that cannot participate in generated plans.
- The independent `Config.Config` environment-decoding package, including
  `FromEnv` derivation, nested structures, structure defaults, optional and
  collection fields, accumulated validation errors, and extensible `EnvValue`
  parsing.
- Built-in environment value parsers for strings, natural numbers, integers,
  booleans, file paths, arrays, and lists, with raw values omitted from built-in
  parse errors.
- `@[lentil_config "PREFIX_"]` integration that derives environment decoding,
  defines the structure's exact environment prefix, and registers an
  effectful configuration bean under Lentil's normal priority rules.
- Standalone Bazel and Lake project definitions, an archive-pinned public
  `rules_lean` dependency, Apache-2.0 licensing, and public contribution,
  security, and conduct documentation.

### Changed

- Bazel and Lake now use Lean 4.35.0. Bazel obtains the toolchain from the
  unified `rules_lean` archive, and the `FromEnv` deriving handler uses Lean's
  meta section for elaboration.
- `Lentil.Signals` keeps SIGINT and SIGTERM listeners active through repeated
  deliveries and stops both on resource release.
