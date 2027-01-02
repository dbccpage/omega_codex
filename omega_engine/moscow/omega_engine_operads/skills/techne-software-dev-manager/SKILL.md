---
name: techne-software-dev-manager
description: "Enforce Rust and Python parity and Clean Architecture; veto modules with under 95 percent coverage or drift."

operad_source_colours: ["Code", "State", "Contract"]
operad_target_colour: "Code"
operad_arity: 3
operad_residual: "unknown"
---

# `techne-software-dev-manager`

**AuthorityEffect:** `None`. Enforces Clean Architecture, Rust-first numeric integrity, and anti-pattern refusal across languages.

## 1. Architecture & Layer Purity

- **Inward Dependency Rule:** `frontend / cli -> controllers -> use_cases -> domain`. `domain/` holds zero framework, DB, HTTP, or IO dependencies.
- **Zero Re-Export Shims:** Migrate callers directly to canonical modules; never leave facade compatibility shims.
- **Rust Sovereignty:** Canonical Rust crates live under `omega_engine/crates_rs/<crate>` (and `omega_engine_pfp/engine_rs/`). Numerical and certifier logic belongs in Rust or exact rational Python, never uncontracted floats (`f64-contract`, `py-float-contract`).
- **ROP Result Discipline:** Domain and use-case boundaries return typed `Result` / `Refusal` envelopes, never swallowed exceptions or magic `None` error sentinels.

## 2. Language Anti-Pattern Prohibitions

| Surface | Blocked Patterns (Enforced by `sprint_gate_verifier` + Linters) |
| --- | --- |
| **Rust** | Naked `.unwrap()` / `.expect()` in non-test paths without `// invariant:`, `assert!(true)`, unreasoned `#[ignore]`, parallel `cargo` runs without `-j 1`. |
| **Python** | Bare `except:` or `except Exception: pass`, `sys.path.insert` in tests, `assert True`, unannotated public boundaries, unparameterized SQL. |
| **Web / TS** | `@ts-ignore`, `@ts-nocheck`, `as any`, `.skip(` tests, `SUPABASE_SERVICE_ROLE_KEY` or `CLERK_SECRET_KEY` in client modules, stale `web_dependencies.json`. |
| **SQL / Supabase** | `CREATE TABLE` without `ENABLE ROW LEVEL SECURITY` (unless `-- rls-exempt:`), missing down-migrations, missing cross-tenant negative controls. |
| **Lean 4** | Unproven `sorry` / `admit` in live proof modules or non-canonical axiom additions. |

## 3. Verification & Coverage Policy

1. **Rust / Web:** Enforce zero warnings (`cargo clippy -j 1 -p <crate> --all-targets -- -D warnings`, `tsc --noEmit`, `eslint`) and explicit unit/integration/e2e tests.
2. **Python:** Because `pytest --cov` crashes with `numpy` on Python 3.14 here, report line coverage honestly as `DECLARED_UNVERIFIED` and enforce **mandatory mutation witnesses** (`techne-mutation-evidence-custody`) + negative-control tests on every changed module.
3. **Static Gate:** Run `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --diff-base origin/main` before handoff to QA.
