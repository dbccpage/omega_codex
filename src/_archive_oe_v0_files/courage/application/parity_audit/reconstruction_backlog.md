# Reconstruction Backlog (Tier A/B/C)

Sequencing principle:
1. Unblock active bridge/module parity first (Tier A).
2. Recover legacy-but-credible math/runtime capabilities (Tier B).
3. Redesign missing or architecturally invalid behavior (Tier C).

## Tier A: Wire existing `omega_engine_os` code

### A1. Activate Python bridge registration in `src/lib.rs`
- Scope:
  - Register `error_bridge::register_exceptions`.
  - Register `symmetry_breaking_engine::register`.
  - Register `courage_bridge::register_pyo3`.
  - Optionally register `app_bridge::register` and `compiler_bridge::register` behind feature gates.
- Dependencies: none.
- Risks: symbol collisions, stale `crate::omega_engine::*` paths inside adapters.
- Target layers: `adapters/`, `contracts/`.

### A2. Expose `perceive` and `choose_solve_path` as pyfunctions
- Scope:
  - Add adapter-level `#[pyfunction]` wrappers around runtime geometry/router APIs.
  - Register in active module init.
- Dependencies: A1.
- Risks: current `PromptGeometry` type is not yet a stable Python DTO.
- Target layers: `adapters/`, `engine/runtime`, `types/`.

### A3. Bridge schema contract tests for solve-critical APIs
- Scope:
  - Verify return schema compatibility for:
    - `sbe_density_matrix`
    - `courage_evaluate_holography`
    - `courage_evaluate_geodesic_prm`
    - `courage_static_analysis`
    - `courage_consecration_gate`
    - `courage_motif_mining`
- Dependencies: A1.
- Risks: latent contract drift vs `solve.py` parsing assumptions.
- Target layers: `contracts/`, `validation/`, `adapters/`.

## Tier B: Recover from legacy/doc patterns with bounded translation

### B1. Recover `tower_projection` adapter
- Scope:
  - Implement `tower_projection(prompt, prompt_meta, depth)` adapter using current tower/type metadata.
  - No direct resurrection of removed `ascent` path.
- Dependencies: A1.
- Risks: old semantics under-specified; needs deterministic fallback behavior.
- Target layers: `adapters/`, `engine/search`, `types/`.

### B2. Recover Lefschetz entrypoint
- Scope:
  - Implement `lefschetz_from_sign_field(sign_field, n_seeds)` as typed bridge over current search/analysis primitives.
- Dependencies: A1.
- Risks: mathematical equivalence claims in textbook may overstate guarantees.
- Target layers: `engine/search`, `adapters/`, `contracts/`, `validation/`.

### B3. Canonicalize QUIP/Cognitive state surfaces
- Scope:
  - Normalize one canonical public type family for cognitive/quip state.
  - Eliminate duplicate/ambiguous runtime structs from public bridge.
- Dependencies: A1.
- Risks: multiple partially overlapping definitions in runtime files.
- Target layers: `types/`, `contracts/`, `adapters/`, `engine/runtime`.

### B4. Canonical compiler facade for AutoP/TQC
- Scope:
  - Define one callable facade API over lex/parse/check/compile + TQC phases.
  - Bind to Python bridge only via stable DTOs.
- Dependencies: A1.
- Risks: currently fragmented implementation across `.compiler` and `engine/tqc_*`.
- Target layers: `engine/`, `adapters/`, `contracts/`, `trace/`.

### B5. Trace/journal schema hardening
- Scope:
  - Define typed trace carriers and validators for JSONL files referenced by solve/intern.
  - Add schema evolution/version fields.
- Dependencies: A1.
- Risks: existing files are loosely structured and may contain historical drift.
- Target layers: `types/`, `trace/`, `validation/`, `adapters/`.

## Tier C: Redesign from first principles

### C1. Rebuild prompt-output renderer (`rs_out_prompt_verbose` and optional `rs_out_prompt`)
- Scope:
  - Define explicit contract for QUIP/system prompt serialization.
  - Implement deterministic renderer with tests.
- Dependencies: A1 (optional), B3.
- Risks: textbook behavior not fully trustworthy as executable spec.
- Target layers: `contracts/`, `engine/runtime`, `adapters/`, `validation/`.

### C2. Everett branch-and-heal public API
- Scope:
  - Specify typed input/output contracts for branching, amplitudes, H^1 defects, CDCL diagnostics, healing outcome.
  - Implement one canonical callable surface for solve.
- Dependencies: A1, B2.
- Risks: existing search modules may be incomplete/incoherent for external contract.
- Target layers: `engine/search`, `contracts/`, `types/`, `adapters/`, `trace/`.

### C3. Typed final verdict contract
- Scope:
  - Replace ad-hoc LLM JSON parsing in final verdict stage with typed contract and validator.
  - Keep LLM as signal source, not schema authority.
- Dependencies: A3, B5.
- Risks: behavior change in downstream narrative/report generation.
- Target layers: `contracts/`, `types/`, `validation/`, `adapters/`, `policy/`.

## Dependency-ordered execution plan

1. A1
2. A2
3. A3
4. B5
5. B1
6. B2
7. B3
8. B4
9. C1
10. C2
11. C3
