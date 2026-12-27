# Principal Architect Review: `src/alephir` and `src/aleph`

**AuthorityEffect:** None. Read-only architectural review under `techne-code-principal-architect` (`L3_logos_techne`). No Rust source files were modified in this pass.

## 1. Quantitative Metrics (Library Code Outside `#[cfg(test)]`)

### `src/alephir` (`7` `.rs` files, `7,674` total LOC)

| File | LOC | `unwrap()` | `expect()` | `unsafe` | `panic!` | `Result` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/lib.rs` | 174 | 0 | 0 | 0 | 0 | 0 |
| `src/outcome.rs` | 191 | 0 | 0 | 0 (1 in doc/str) | 0 | 3 |
| `src/expr.rs` | 1,899 | 0 | 1 | 0 | 0 | 10 |
| `src/inventory.rs` | 958 | 0 | 7 | 0 | 0 | 2 |
| `src/store.rs` | 3,218 | 0 | 0 | 26 | 0 | 35 |
| `src/bin/aleph_ir.rs` | 909 | 0 | 1 | 0 | 0 | 5 |
| `src/bin/aleph_ir_subst_verify.rs` | 325 | 0 | 0 | 0 | 0 | 3 |

*Crate hygiene notes:* `#![deny(unsafe_code)]` is set at crate root (`src/lib.rs`), `unwrap()` and `panic!` counts are `0` in library code, and `serde_json` enables `arbitrary_precision` + `unbounded_depth`.

### `src/aleph` (`12` `.rs` files, `995` total LOC)

| File | LOC | `unwrap()` | `expect()` | `unsafe` | `panic!` | `Result` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/lib.rs` | 17 | 0 | 0 | 0 | 0 | 0 |
| `src/auth.rs` | 48 | 0 | 0 | 0 | 0 | 1 |
| `src/dual.rs` | 74 | 0 | 0 | 0 | 0 | 0 |
| `src/fence.rs` | 124 | 0 | 0 | 0 | 0 | 0 |
| `src/finite_models.rs` | 103 | 0 | 0 | 0 | 0 | 1 |
| `src/mark.rs` | 44 | 0 | 0 | 0 | 0 | 0 |
| `src/minus_one.rs` | 145 | 0 | 0 | 0 | 0 | 1 |
| `src/obstruction.rs` | 69 | 0 | 0 | 0 | 0 | 3 |
| `src/refinement.rs` | 69 | 0 | 0 | 0 | 0 | 1 |
| `src/relation.rs` | 66 | 0 | 0 | 0 | 0 | 2 |
| `src/wire.rs` | 176 | 0 | 0 | 0 | 0 | 2 |
| `src/bin/aleph_check.rs` | 60 | 0 | 0 | 0 | 0 | 1 |

*Crate hygiene notes:* Zero `unsafe`, zero `unwrap()`, zero `expect()`, zero `panic!` across the entire crate.

## 2. Findings — `src/alephir`

| ID | Severity | Finding | Evidence | Smallest Remediation |
| --- | --- | --- | --- | --- |
| **F1** | **P1** | Hand-rolled `libsqlite3-sys` C FFI (`26` `unsafe` blocks) in `store.rs` overrides crate-level `#![deny(unsafe_code)]`. | `store.rs:1` (`#![allow(unsafe_code)]`), `store.rs:267–553`, `Cargo.toml:25` | Isolate raw FFI into `infrastructure/sqlite_ffi.rs` with strict safety docs, or adopt `rusqlite` once vendored in the offline Cargo cache. |
| **F2** | **P1** | God-module coupling: `store.rs` (`3,218` LOC) and `expr.rs` (`1,899` LOC) combine domain algorithms, SQLite schema/queries, and wire DTOs in a single flat crate. | `src/lib.rs:13–16` | Partition into `domain/` (`outcome`, `expr`, `module_identity`), `application/` (`ingest`, `query`, `inventory`), and `infrastructure/` (`sqlite_store`, `git_tree`). |
| **F3** | **P2** | `7` `.expect(...)` calls in `inventory.rs` (lines `229`, `383`, `438`, `476`, `605`, `646`, `648`) and `1` each in `expr.rs:57` and `aleph_ir.rs:35` rely on internal invariants instead of returning `Result`. | `src/alephir/src/inventory.rs` | Convert internal invariant checks in `inventory.rs` to return `EngineError` or `RefusalReason` via `?`. |
| **F4** | **P2** | `inventory.rs` invokes `std::process::Command` (`git ls-tree`) inside the same module as pure Tarjan SCC / `dep-fp/v1` graph logic. | `src/alephir/src/inventory.rs` | Split pure graph/canon rules from the `git` subprocess adapter so unit tests run with zero process spawning. |
| **F5** | **P2** | `Component`, `ModulePath`, `ObstructionWitness`, and `RefusalReason` use plain `String` fields (primitive obsession) for digests, keys, and failure codes. | `src/lib.rs:19`, `src/outcome.rs:22–50` | Introduce validated newtypes (`Sha256Hex`, `NodeKey`, `FailureCode`) where serialization stays unchanged (`#[serde(transparent)]`). |
| **F6** | **P3** | Missing `Cargo` workspace or crate-level boundary lint preventing `domain` modules from importing `libsqlite3-sys`. | `src/alephir/Cargo.toml` | Either add a `cargo-modules` / AST check or separate `alephir-core` (zero C deps) from `alephir-store`. |

## 3. Findings — `src/aleph`

| ID | Severity | Finding | Evidence | Smallest Remediation |
| --- | --- | --- | --- | --- |
| **A1** | **P2** | Stringly-typed errors: every fallible function returns `Result<_, String>` rather than a structured error enum (`thiserror` or domain `AlephError`). | `obstruction.rs:22,42,58`, `wire.rs:90` | Replace `String` with a small `#[derive(Debug, Clone, PartialEq, Eq)] pub enum AlephError` implementing `Display` + `std::error::Error`. |
| **A2** | **P2** | `wire.rs` uses `.unwrap_or(Value::Null)` when serializing verdicts, masking hypothetical serialization failures as silent `null`. | `wire.rs:106,110,114,118` | Propagate serialization failure via `.map_err(|e| AlephError::Serialize(e.to_string()))` and `.and_then(...)`. |
| **A3** | **P3** | `wire.rs` handles JSONL dispatch in the same crate as pure finite models (`mark`, `minus_one`, `obstruction`, `refinement`, `relation`, `auth`, `dual`, `fence`). | `src/aleph/src/lib.rs` | Keep current single crate (only `995` LOC; ceremony decision matrix favors minimal structure), but guard purity with a rule that domain modules never import `wire` or `serde_json`. |
| **A4** | **P3** | `obstruction::find_first_obstruction` and `src/alephir/src/outcome.rs` share the same conceptual obstruction-witness contract without a shared type. | `src/aleph/src/obstruction.rs:7–10`, `src/alephir/src/outcome.rs:22–36` | Document the mapping between finite `Cert { a, b }` indices and content-addressed `ObstructionWitness` keys (or extract a shared crate only when runtime coupling is actually needed). |

## 4. Overall Assessment

- **`src/aleph`:** Strong pure-core discipline (`995` LOC, `0` `unsafe`, `0` `unwrap`, `0` `expect`, `0` `panic!`). Only typed error enums (`A1`) and removing `unwrap_or(Value::Null)` (`A2`) warrant near-term hardening.
- **`src/alephir`:** Solid outcome-vs-error modeling (`MathematicalOutcome` vs `EngineError`) and zero `unwrap()`/`panic!`, but `store.rs` (`3,218` LOC, `26` `unsafe` blocks) and `inventory.rs` (`7` `expect()` + mixed `git` subprocess) are the top refactoring targets before porting `generalize.rs`, `detect.rs`, and `compress.rs`.
