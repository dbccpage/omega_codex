---
pattern_id: AP_PY_020
name: dynamic_namespace_wildcard_injection
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_020_explicit_static_reexports
language: python
authority_effect: None
---

# Anti-Pattern: Dynamic Namespace Wildcard Injection (`AP_PY_020`)

## Description

Iterating over `vars(module)` and dynamically mutating module globals via `globals().update(...)` or `globals()[k] = v` to synthesize module exports or aggregate submodules bypasses static analysis, breaks type checking, leaks internal helpers and standard library modules into public interfaces, and creates invisible transitive dependencies.

## Detection Signature

- AST Pattern: Call to `globals().update(...)` with dictionary comprehension over `vars(...)`.
- Regex: `globals\(\)\.update\(` in Python source files.

## Hazard & Failure Mode

- Disables static analysis and import resolution in `ruff`, `mypy`, and IDE language servers.
- Leaks internal validation helpers (`_fail`, `_require_*`), temporary loop iterators, and third-party modules into package namespaces.
- Induces hidden runtime failures when subordinate modules rely on transitive imports (e.g. `json.loads` without direct `import json`).
- Violates `RULE_PYTHON_NO_DYNAMIC_NAMESPACE_INJECTION_001`.

## Dual Healthy Pattern

See [HP_PY_020_explicit_static_reexports](../../helpful/python/HP_PY_020_explicit_static_reexports.md).
