# `src/normal_forms` — Canonical Normal Forms Rust Crate

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This crate is the canonical home for Normal Forms Rust implementation code and tests backing [`ANA-057-NORMAL-FORMS`](../../atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md).

## Related Canonical Homes

- **Canonical Lean 4:** [`fm/lean/NormalForms/`](../../fm/lean/NormalForms/README.md) (`lake build NormalForms`, `leanprover/lean4:v4.35.0`)
- **Temporary Lean 4 staging:** [`atlas/ANA-057-NORMAL-FORMS/lean4/`](../../atlas/ANA-057-NORMAL-FORMS/lean4/README.md)
- **Claim ledger & maps:** [`paper_claim_ledger.md`](../../atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md), [`paper_lean_reference_map.yaml`](../../atlas/ANA-057-NORMAL-FORMS/paper_lean_reference_map.yaml), [`paper_rust_reference_map.yaml`](../../atlas/ANA-057-NORMAL-FORMS/paper_rust_reference_map.yaml)

## Implemented Slices (`contracts/` + `cochain/` + `relational/`)

- `src/lib.rs` — `#![forbid(unsafe_code)]`, `AUTHORITY_EFFECT = AuthorityEffect::None`, `CERTIFIED_IMPLIES_AUTHORIZED = false`.
- `src/contracts/mod.rs` — strict `AuthorityEffect::None` deserialization, closed 16-member `CanonicalTerminal`, `CLASSICAL_TRUE_NF_IDS` (11 IDs), `ContractStem`, `NormalFormContract` (wire aliases + corpus JSON with `definition.quadrilateral` fallback), `validate_contract` (`CATEGORY_CONFUSION` and authority escalation checks), `audit_contracts_json_dir`, and `BoundaryRecord`.
- `src/cochain/bqnf_slice.rs` — checked `i64` coboundary `d0`, `residual`, `circulation3`, `potential_repairs_cycle`, declared-face `d1 ∘ d0`, `d1_triangle`, `group_sum`, `MeanRatio` (`i128` cross-multiplication), `SumCount` insert/update/delete (empty delete refused), `route_transition`, and `balanced_defect`.
- `src/cochain/exactness.rs` — directed-multigraph exactness checker (`Witness::{Potential, Cycle}`) with typed `ExactnessError` and checked `i64` arithmetic.
- `src/cochain/bqnf_extrema.rs` — BQNF terminal routing, non-invertible extremum deletion routing, `extremum_2_cochain`, and scaled-integer quantile-sketch routing.
- `src/cochain/sign_packet.rs` — 5-way exhaustive routing on `SignPacketMetrics`.
- `src/cochain/switching.rs` — `IntegralCochain`, `TriangleSigns`, general F2 spanning-forest switching (`SwitchGraph`, `ForestWitness`, `validate_forest`, `normal`, `fundamental_cycle`, `chord_count`, `root_count`), `bssnf_eliminate_edge`, and `MeronPair`.
- `src/cochain/hodge_zfnf.rs` — `C_4` coboundary/harmonic orthogonality (`i128`), symmetric reduced `ExactRat` (zero floats; `i128::MIN` refused across constructors and arithmetic), and `zfnf_duality_route`.
- `src/relational/schema.rs` — `AttrSet`, `FunctionalDependency`, `MultivaluedDependency`, `JoinDependency`, `RelationalSchema`, `compute_attribute_closure`, `compute_minimal_cover`, and `check_{1nf,2nf,3nf,eknf,bcnf,4nf,5nf}`.
- `src/relational/chase.rs` — FD chase with `ChaseOptions::full()` (`early_exit = false`), `ChaseStatus::BudgetUnknown` on exhaustion, and symbol-invariant `tableau_cell_partition`.
- `src/relational/decomposition.rs` — `heath_binary_split`, `fagin_binary_split`, `project_functional_dependencies`, `is_lossless_decomposition` (including 1-component identity handling), `is_dependency_preserving`, and `synthesize_3nf_bernstein`.
- `src/relational/six_nf.rs` — `maximal_proper_components` and `check_6nf` with heading-mismatch refusal and subsingleton-domain failure boundary.

Library code under `src/` contains zero `.unwrap()`, zero `.expect()`, zero `f32`, and zero `f64`.

## Verification Commands

```powershell
cargo test --manifest-path src/normal_forms/Cargo.toml --offline
cargo test --manifest-path src/normal_forms/Cargo.toml --offline --release
cargo clippy --manifest-path src/normal_forms/Cargo.toml --offline --all-targets -- -D warnings
```

## Pending Slices & Legacy Sources (Not Deleted Yet)

Pending modules to migrate after `contracts/` + `cochain/` + `relational/`: `domain/`, `composition/`, `ir/`.

| Legacy Location | Contents | Status |
| --- | --- | --- |
| `code/rust/core/contracts/normal_forms.rs` | `smplx.nf.contract.v0` envelope, `BoundaryRecord` | Consolidated into `src/contracts/mod.rs` (legacy kept) |
| `code/rust/checks/checks_g03/{bqnf_exactness,bqnf_slice}.rs` | Multigraph exactness checker & BQNF slice | Consolidated into `src/cochain/{exactness,bqnf_slice}.rs` (legacy kept) |
| `code/rust/checks/normal_forms/` | `domain/`, `contracts/`, `cochain/`, `composition/`, `ir/`, 29 tests | Pending migration of `relational/`, `domain/`, `composition/`, `ir/` |
| `atlas/ANA-000-ALEPH/code/rust/src/smith_normal_form.rs` | Integer Smith normal form | Pending |
| `atlas/ANA-005-SMPLX/000_simplex_autop/code/auto_p/compiler/sql_normal_form.rs` | Single-profile AutoP BCNF SQLite compiler | Pending |
