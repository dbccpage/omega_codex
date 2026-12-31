# `src/normal_forms` — Canonical Normal Forms Rust Crate

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This crate is the canonical home for Normal Forms Rust implementation code and tests backing [`ANA-057-NORMAL-FORMS`](../../atlas/ANA-010-NORMAL-FORMS/paper_claim_ledger.md).

## Related Canonical Homes

- **Canonical Lean 4:** [`fm/lean/NormalForms/`](../../fm/lean/NormalForms/README.md) (`lake build NormalForms`, `leanprover/lean4:v4.35.0`)
- **Flat YAML contract estate:** [`atlas/ANA-010-NORMAL-FORMS/normal_forms/`](../../atlas/ANA-010-NORMAL-FORMS/normal_forms/root_normal_forms_index.yaml) (0 subfolders, 76 flat files)
- **Claim ledger & maps:** [`paper_claim_ledger.md`](../../atlas/ANA-010-NORMAL-FORMS/paper_claim_ledger.md), [`paper_lean_reference_map.yaml`](../../atlas/ANA-010-NORMAL-FORMS/paper_lean_reference_map.yaml), [`paper_rust_reference_map.yaml`](../../atlas/ANA-010-NORMAL-FORMS/paper_rust_reference_map.yaml)

## Implemented Slices (`contracts/` + `cochain/` + `relational/` + `domain/` + `composition/`)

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
- `src/domain/freshness.rs` — observer-relative freshness preorder (`observer_leq`), scope-firewall precedence, missing-lag `ConservativeInvalidate`, and SLA step routing (`NF-17`).
- `src/domain/epistemic_quotient.rs` — checked `i128` 2×3 linear measurement map and kernel check (`NF-18`).
- `src/domain/passage.rs` — 9-store `PState`, 11-event `PEvent`, four obstruction gates, `repair_family`, `extension_proposals`, guarded `step`, and `replay_p` (`NF-19`).
- `src/domain/hitting_profile.rs` — finite `profile`, `equiv_l`, and maximal saturated representative `sat_l` (`NF-15`).
- `src/composition/sha256.rs` — pure-`std` FIPS 180-4 SHA-256 (`zero unsafe`, zero extra dependencies).
- `src/composition/ledger.rs` — canonical sorted-key compact JSON encoding, `build_sealed_loss_ledger`, and `verify_loss_ledger_integrity` rejecting unsealed ledgers, authority escalation, tail truncation (`RecordCountMismatch`), and digest tampering (`DigestTampered`) (`NF-26`).

Library code under `src/` contains zero `.unwrap()`, zero `.expect()`, zero `f32`, and zero `f64`.

## Verification Commands

```powershell
cargo test --manifest-path src/normal_forms/Cargo.toml --offline
cargo test --manifest-path src/normal_forms/Cargo.toml --offline --release
cargo clippy --manifest-path src/normal_forms/Cargo.toml --offline --all-targets -- -D warnings
```

## Pending Slices & Legacy Sources (Not Deleted Yet)

The full 7-file modular `src/ir/` subsystem is now ported (`v0.6.0`). Legacy sources remain read-only on disk pending explicit retirement.

| Legacy Location | Contents | Status |
| --- | --- | --- |
| `code/rust/core/contracts/normal_forms.rs` | `smplx.nf.contract.v0` envelope, `BoundaryRecord` | Consolidated into `src/contracts/mod.rs` (legacy kept) |
| `code/rust/checks/checks_g03/{bqnf_exactness,bqnf_slice}.rs` | Multigraph exactness checker & BQNF slice | Consolidated into `src/cochain/{exactness,bqnf_slice}.rs` (legacy kept) |
| `code/rust/checks/normal_forms/` | `domain/`, `contracts/`, `cochain/`, `composition/`, `ir/`, 29 tests | Reference for full parity migration (legacy kept) |
| `atlas/ANA-000-ALEPH/code/rust/src/smith_normal_form.rs` | Integer Smith normal form | Pending |
| `atlas/ANA-005-SMPLX/000_simplex_autop/code/auto_p/compiler/sql_normal_form.rs` | Single-profile AutoP BCNF SQLite compiler | Pending |

## Added Subsystems (`v0.5.0`, `NF-28`–`NF-36`)

All 81 files under `atlas/ANA-010-NORMAL-FORMS/code/` are accounted for with explicit `port_grade` (`FULL_PORT`, `BOUNDED_FINITE_SLICE`, or `NON_RUNTIME_DOC_OR_SCRIPT`) under `source_port_coverage` in `atlas/ANA-010-NORMAL-FORMS/paper_rust_reference_map.yaml`.

| Module | Grade / Scope |
| --- | --- |
| `rop/` | `FULL_PORT` — Typed `RopResult` and structured `Refusal` carriers (`NF-28`) |
| `contracts/{golden,parser}.rs` | `BOUNDED_FINITE_SLICE` — Golden fields/definitions, parser, v0/v1, migration, catalog, totality, allowlisted SQL (`NF-29`) |
| `cochain/repair.rs` | `BOUNDED_FINITE_SLICE` — Explicit-op CDC replay with checked sums, validator, strict `fsign`, sales total, S(n) form names (`NF-30`) |
| `relational/extensions.rs` | `BOUNDED_FINITE_SLICE` — MVD trivial/superkey, ETNF/RFNF/SKNF over a declared JD theory, DKNF screen, PNF nest/unnest, GYO, temporal 6NF, BCNF decomposition (`NF-31`) |
| `domain/forms.rs` | `BOUNDED_FINITE_SLICE` — ASRF guard, integer weight normalization, ledger diff, finite topology closure, checked level indices (`NF-32`) |
| `tower/` | `FULL_PORT` (`v0.8.6`) — Grammar-000 parser, golden corpus, levels 0-8 validator; Python outputs pinned in `tests/data/` (`NF-33`) |
| `ir/` | `FULL_PORT` (`v0.6.0`) — 7-file modular NF-IR (`value.rs`, `prng.rs`, `kernel.rs`, `subsumption.rs`, `wiring.rs`, `lowering.rs`, `mod.rs`): Python-compatible JSON equality (zero floats), pure-integer `SeededMt19937`, WDP/OBNF witness micro-kernel + `decode_from_finite`, 13-arrow subsumption poset & DCE, 7-level terminal severity semilattice + pure-`std` SHA-256 Merkle loss-chain custody + independent verifier guard, SQLite trigger DDL, seeded counterexample fixture synthesis, and strict scalar lowering (`tests/ir_{kernel,subsumption,wiring,lowering}_tests.rs`, `NF-16`, `NF-34`) |
| `composition/multi_hop.rs` | `BOUNDED_FINITE_SLICE` — Lossless key-based project-and-rejoin, transport hop, monotone watermarks, paid revenue, evidence-only certificate status (`NF-35`) |
| `ai/` | `BOUNDED_FINITE_SLICE` — Structured WDNF cut, structured OBNF collision, CODA_MUR token conservation & protected-determinant checks, ASRF, freshness (`NF-36`) |

> v0.8.3 note: the ANA-057 (`atlas/ANA-010-NORMAL-FORMS/`) open-obligation discharges at v0.8.0–v0.8.3 are Lean-only (`NF-43` to `NF-48` in `fm/lean/NormalForms/`); this Rust crate is unchanged and remains at 60 passing tests (debug and release, clippy clean). The nearest existing finite checker coverage for each claim is recorded in `paper_rust_reference_map.yaml`.
