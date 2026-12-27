# `src/normal_forms` — Canonical Rust Crate Blueprint

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This directory is the designated canonical home for Normal Forms Rust implementation code and tests backing [`ANA-057-NORMAL-FORMS`](../../atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md). It is **not** scaffolded with stub code yet; this README documents the single-owner layout and falsifying test matrix prior to implementation.

## Related Canonical Homes

- **Canonical Lean 4:** [`fm/lean/NormalForms/`](../../fm/lean/NormalForms/README.md) (`lake build NormalForms`, `leanprover/lean4:v4.35.0`)
- **Temporary Lean 4 staging:** [`atlas/ANA-057-NORMAL-FORMS/lean4/`](../../atlas/ANA-057-NORMAL-FORMS/lean4/README.md)
- **Claim ledger & maps:** [`atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md`](../../atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md), [`paper_lean_reference_map.yaml`](../../atlas/ANA-057-NORMAL-FORMS/paper_lean_reference_map.yaml), [`paper_rust_reference_map.yaml`](../../atlas/ANA-057-NORMAL-FORMS/paper_rust_reference_map.yaml)

## Legacy Sources To Consolidate (Do Not Delete Yet)

| Legacy Location | Contents | Consolidation Target |
| --- | --- | --- |
| `code/rust/core/contracts/normal_forms.rs` | `smplx.nf.contract.v0` envelope, `AuthorityEffect::None`, boundary record | `src/normal_forms/contracts/` |
| `code/rust/checks/normal_forms/` | `domain/`, `contracts/`, `cochain/`, `composition/`, `ir/`, 29 integration tests | `src/normal_forms/{domain,contracts,cochain,composition,ir,tests}/` |
| `code/rust/checks/checks_g03/{bqnf_exactness,bqnf_slice}.rs` | Multigraph potential/cycle exactness checker & BQNF slice (`i64` checked math) | `src/normal_forms/cochain/{exactness,bqnf_slice}.rs` |
| `atlas/ANA-000-ALEPH/code/rust/src/smith_normal_form.rs` | Integer Smith normal form | `src/normal_forms/cochain/smith.rs` (or keep domain-owned & re-export) |
| `atlas/ANA-005-SMPLX/000_simplex_autop/code/auto_p/compiler/sql_normal_form.rs` | Single-profile AutoP BCNF SQLite compiler | Keep caller in `auto_p` or delegate binary FD split here |

## Proposed Module Layout

```text
src/normal_forms/
  Cargo.toml
  src/
    lib.rs
    domain/        # Pure types: Rational (no floats), Error/Refusal, Freshness, EpistemicQuotient, Passage, Topology, QuantumForms, Tower
    contracts/     # smplx.nf.contract.v0 schema, catalog (112 IDs), quadrilateral validator, 16 canonical terminals
    relational/    # 0NF-6NF, BCNF, EKNF, ETNF, RFNF, SKNF, DKNF (scoping), NF2, FD closure, minimal cover, chase (early_exit=false), Heath/Fagin splits
    cochain/       # bqnf_slice, bqnf_repair, bqnf_extrema, quantile_sketch, exactness, sign_packet, triangle_gauge, switching (T1-T5), hodge, sign_switching
    composition/   # Multi-hop pipelines, watermark tracking, LossLedger SHA-256 custody
    ir/            # Kernel, lowering, subsumption, wiring, finite kernel-refinement decoder
  tests/           # Falsifying test suites mapped 1:1 to NF-01..NF-26
```

## Required Falsifying Test Matrix

1. **Authority & demarcation (`NF-01`, `NF-02`):** `AuthorityEffect::None` blocks promotion; the 11 classical true NFs are separated from the 101 extended forms.
2. **Classical relational (`NF-03`–`NF-07`):**
   - `R(Student, Course, Instructor)` with `{Student, Course} -> Instructor` and `Instructor -> Course` splits `3NF = true` vs `BCNF = false`.
   - Lossy join decomposition rejected; Heath (FD) and Fagin (MVD) binary splits reconstruct losslessly.
   - Attribute closure, minimal cover, and chase confluence under permuted FD/JD sequences (`early_exit = false`).
   - 6NF rejects missing heading coverage and subsingleton-domain collapse.
3. **BQNF & change (`NF-08`–`NF-14`):**
   - Zero-residual potential verification vs nonzero 3-cycle circulation refusal; checked `i64` overflow refuses (never wraps).
   - Balanced defect `(1, -1, 0)` has zero circulation yet nonzero residual under zero potential.
   - Scalar mean insufficiency on `{1,5}` / `{2,3,4}` vs `(SUM, COUNT)` exactness; empty delete refused.
   - Scalar `maxL` deletion failure on `[10,9]` vs `[10,2]` resolved by 2-cochain `(max, runner_up)`.
   - Quantile tolerance boundary (equal vs over tolerance vs empty/missing sketch).
   - Sign-packet 5-way exhaustive routing; CDC watermark missing before-image refusal.
4. **Representation, observation & substrate (`NF-15`–`NF-26`):**
   - Finite kernel-refinement decoder roundtrip; freshness scope firewall precedes lag check; missing lag yields `ConservativeInvalidate`.
   - Unlicensed extension proposal does not execute; EQNF linear-kernel invariance.
   - Odd-triangle switching obstruction and general spanning-forest switching `T1`–`T5` + chord count identity.
   - `C_4` coboundary/harmonic orthogonality; exact rational ZFNF (zero floats) and positive duality gap escalation.
   - `LossLedger` digest tampering rejected (`LossLedgerTampered`); `smplx.nf.contract.v0` quadrilateral & roundtrip validation.

