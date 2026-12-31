# Omega Engine Parity Matrix (Code-First)

Scope baseline:
- Runtime orchestrator: `anomalon_kernel/courage/application/solve.py`
- Textbook source of claims: `anomalon_kernel/omega_core/.textbooks/textbook_omega_engine/textbook.md`
- Current Rust surface: `anomalon_kernel/omega_core/src/omega_engine_os/**` and `anomalon_kernel/omega_core/src/lib.rs`

Status legend:
- `Present`: implemented and currently wired in active call path
- `Partial`: implementation exists but not wired, not exported, or contract/path mismatch
- `Missing`: no credible implementation at current boundaries
- `Deprecated/Obsoleted`: textbook claim references intentionally replaced legacy architecture/path

## Global counts

- Present: 5
- Partial: 21
- Missing: 7
- Deprecated/Obsoleted: 7
- Total capabilities classified: 40

## Capability inventory

| capability_id | name | textbook anchor | observed proof paths | status | tier | missing_link / recovery method |
|---|---|---|---|---|---|---|
| CAP-001 | CLI `solve` dispatch | Part I §1.2 | `anomalon_kernel/courage/cli.py` (`solve` branch) | Present | N/A | Already active |
| CAP-002 | CLI `bezdomny` dispatch | Part I §1.2 | `anomalon_kernel/courage/cli.py` (`bezdomny` branch) | Present | N/A | Already active |
| CAP-003 | Solve pipeline act sequencing | Part II §2.1 | `solve.py:783-801` | Present | N/A | Already active |
| CAP-004 | Narrative writer (UNS file output) | Part XIV | `solve.py:2417-2442` | Present | N/A | Already active |
| CAP-005 | Intern integrity checks (trace/compost existence) | Part II §2.1.11 / Part XIII | `solve.py:2229-2301` | Present | N/A | Already active |
| CAP-006 | `perceive` Python bridge function | Part II §2.1.2 / Appendix A | Rust `engine/runtime/solve_router.rs:18` has function, but no active PyO3 export in `src/lib.rs` | Partial | Tier A | Wire `perceive` into active `#[pymodule]` (`omega_core`) with `#[pyfunction]` adapter |
| CAP-007 | `rs_out_prompt_verbose` bridge | Part II §2.1.2 / Appendix A | Imported by `solve.py:861`; no symbol found in `omega_engine_os` | Missing | Tier C | Re-specify QUIP prompt serializer contract, implement in adapters/python |
| CAP-008 | `sbe_density_matrix` bridge | Part II §2.1.2 / Part IV | Exists at `adapters/python/symmetry_breaking_engine.rs:179`, registered locally there | Partial | Tier A | Call `symmetry_breaking_engine::register(...)` from active `src/lib.rs` |
| CAP-009 | `courage_evaluate_holography` bridge | Part II §2.1.2 | Exists at `adapters/python/courage_bridge.rs:1377` | Partial | Tier A | Wire `courage_bridge::register_pyo3(...)` into active module |
| CAP-010 | antibody load/format APIs | Part II §2.1.3 | `courage_bridge.rs:351/462/488` | Partial | Tier A | Same as CAP-009 (bridge registration) |
| CAP-011 | `tower_projection` bridge | Part II §2.1.2 / Appendix A | Imported by `solve.py:1064`; no symbol found in `omega_engine_os` | Missing | Tier B | Recover from legacy ascent/tower logic or replace with adapter over current tower metadata |
| CAP-012 | `semantic_feature_vector` bridge | Part II §2.1.* | `courage_bridge.rs:534` | Partial | Tier A | Register courage bridge in `src/lib.rs` |
| CAP-013 | `lefschetz_from_sign_field` bridge | Part II §2.1.2 / Part X §10.3 | Imported by `solve.py:1112`; no symbol found | Missing | Tier B | Recover from legacy Lefschetz module and wrap as typed adapter API |
| CAP-014 | `everett_branch_and_heal` bridge | Part II §2.1.5 / Part VI | Imported by `solve.py:1131`; no symbol found | Missing | Tier C | Redesign branch+heal API against new operator/search contracts |
| CAP-015 | geodesic PRM evaluator | Part II §2.1.4 | `courage_bridge.rs:1325`, engine has `engine/geodesic_prm.rs` | Partial | Tier A | Register bridge + verify result schema parity with `solve.py` |
| CAP-016 | static analysis gate (Margarita) | Part II §2.1.5 | `courage_bridge.rs:1201` + fallback exists in `solve.py` | Partial | Tier A | Register bridge; keep fallback as resilience path |
| CAP-017 | ablation study API | Part II §2.1.7 | `courage_bridge.rs:663` | Partial | Tier A | Register bridge |
| CAP-018 | rotation hint API | Part II §2.1.7 | `courage_bridge.rs:704` | Partial | Tier A | Register bridge |
| CAP-019 | Hamiltonian antibodies API | Part II §2.1.8 | `courage_bridge.rs:757` | Partial | Tier A | Register bridge |
| CAP-020 | MGO extractor API | Part II §2.1.8 | `courage_bridge.rs:1398` | Partial | Tier A | Register bridge |
| CAP-021 | torsion ratio API | Part II §2.1.9 | `courage_bridge.rs:1049` | Partial | Tier A | Register bridge |
| CAP-022 | consecration gate API | Part II §2.1.9 | `courage_bridge.rs:906` | Partial | Tier A | Register bridge |
| CAP-023 | motif mining API | Part II §2.1.11 / Part XIII | `courage_bridge.rs:1077` | Partial | Tier A | Register bridge |
| CAP-024 | typed Python exceptions (`MathPreconditionError`, etc.) | Part II §2.2 | Defined in `adapters/python/error_bridge.rs` but not registered from `src/lib.rs` | Partial | Tier A | Call `error_bridge::register_exceptions(m)` in active module init |
| CAP-025 | Appendix A registration block parity (`anomalon_core` module with broad exports) | Appendix A §Registration | Textbook snippet at `textbook.md:1740-1789` vs active `src/lib.rs` exporting only `hello` | Deprecated/Obsoleted | N/A | Replace textbook with current canonical registration architecture |
| CAP-026 | Legacy clean architecture paths `oe_domain/oe_application/oe_adapters/oe_infrastructure` | Part III §3.1 | Paths absent under `src/` | Deprecated/Obsoleted | N/A | Update docs to `omega_engine_os/{types,engine,adapters,...}` |
| CAP-027 | Ascent tower module path references (`crate::ascent::*`) | Appendix A / multiple sections | `src/ascent` absent; `solve.py` still references ascent path in Act VII narrative | Deprecated/Obsoleted | N/A | Remove ascent-bound claims or map to `omega_engine_os` replacements |
| CAP-028 | SBE trace/fidelity/bures API family | Part IV | Exists in `symmetry_breaking_engine.rs` (`sbe_trace_distance`, `sbe_fidelity`, etc.) | Partial | Tier A | Register SBE bridge in active PyO3 module |
| CAP-029 | QUIP state model (`CognitiveState`/`QuipState`) | Part V | Candidate structs exist in runtime files (`density_matrix_snapshot.rs`, `quantum_density.rs`) | Partial | Tier B | Normalize one canonical type path and expose stable adapter API |
| CAP-030 | Everett/CDCL engine path | Part VI | Candidate files exist (`engine/search/everett_*`), not exposed to Python solve path | Partial | Tier B | Recover callable entrypoint + contract tests, then bridge export |
| CAP-031 | Compiler six-phase pipeline (AutoP) | Part VII | `.compiler/*` modules and engine TQC modules exist | Partial | Tier B | Define single canonical compiler facade API and export path |
| CAP-032 | TQC compiled IR contracts in active bridge | Part VII §7.3 | TQC modules present (`engine/tqc_*.rs`) but no active Python bridge export from `lib.rs` | Partial | Tier B | Add typed bridge DTOs + register compiler bridge |
| CAP-033 | Proof solver 9-phase runtime callable from solve path | Part VIII | Many search modules exist; no direct bridge wired for solve pipeline | Partial | Tier B | Build explicit solver facade from `engine/search/*` and expose |
| CAP-034 | EpistemicTrace bridge linkage | Part VIII §8.4 | Trace modules exist (`trace/tower_health.rs`), plus `solve.py` file journaling | Partial | Tier B | Unify Rust trace schema with Python JSONL writer contracts |
| CAP-035 | Curator verdict mapping schema stability | Part VIII §8.5 | Current verdict is largely Python+LLM JSON parsing in `solve.py:2054+` | Missing | Tier C | Redesign typed verdict contract in Rust/Python boundary |
| CAP-036 | JSONL knowledge store schemas (`unified_oe_trace`, etc.) | Part XIII | Files written/read by Python pipeline, but no strict shared typed contracts | Partial | Tier B | Define typed schema carriers in `omega_engine_os/types` + adapter validators |
| CAP-037 | UNS section-to-code-file map correctness | Appendix E | Textbook map points to legacy paths; code has moved | Deprecated/Obsoleted | N/A | Rewrite mapping appendix against current filesystem |
| CAP-038 | `rs_out_prompt` bridge (non-verbose variant) | Appendix A | Mentioned in textbook registration; no observed current symbol | Missing | Tier C | Rebuild or drop claim; align with prompt-geometry APIs |
| CAP-039 | `choose_solve_path` Python export | Appendix A | Rust function exists (`solve_router.rs`) but no active bridge registration | Partial | Tier A | Add pyfunction adapter + register in module init |
| CAP-040 | `anomalon_core` module name parity | Appendix A | Textbook uses `anomalon_core`; active module name in `src/lib.rs` is `omega_core` | Deprecated/Obsoleted | N/A | Either alias module name at build/packaging layer or update textbook/solve imports |

## Decision notes

- Code-first precedence applied whenever textbook prose conflicted with active exports.
- Presence of a Rust function alone does not count as `Present`; for solve parity it must be callable from the active bridge/module path expected by `solve.py`.
