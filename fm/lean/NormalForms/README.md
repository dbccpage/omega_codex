# Canonical Normal Forms Lean 4 Home (`fm/lean/NormalForms`)

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This directory is the **single canonical Lean 4 home** for [`ANA-057-NORMAL-FORMS`](../../../atlas/ANA-057-NORMAL-FORMS/paper_claim_ledger.md).

## Package & Toolchain

- **Lake manifest:** [`fm/lean/lakefile.toml`](../lakefile.toml) (`[[lean_lib]] name = "NormalForms"`, `srcDir = "NormalForms"`)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0` ([`fm/lean/lean-toolchain`](../lean-toolchain))
- **Build command (cwd `fm/lean`):**
  ```powershell
  lake build NormalForms
  ```
- **Temporary testing ground (non-canonical):** [`atlas/ANA-057-NORMAL-FORMS/lean4/`](../../../atlas/ANA-057-NORMAL-FORMS/lean4/README.md)

## Canonical Modules

| Module | File | Role & Scope |
| --- | --- | --- |
| `NormalFormsCore` | `NormalFormsCore.lean` | Core meta-schema, 16 canonical terminals, authority fence, BCNF→3NF checker implication, BQNF routing & extremum/quantile checks, observer freshness preorder, C4 orthogonality identity, BSS-NF single-edge elimination, MIC-NF pair cancellation, ZFNF integer gap check, EQNF 2×3 kernel invariance, chase row monotonicity. Imports `Aleph.«0.0.0.0.4.Refinement»`. |
| `FiniteNormalFormObligations` | `FiniteNormalFormObligations.lean` | Named obligation re-exports `OWE-4368` through `OWE-4377` referencing `NormalFormsCore`. |
| `NormalFormLaws` | `NormalFormLaws.lean` | Integral cochain and F2 triangle normal-form laws (soundness, idempotence, completeness, odd-triangle switching obstruction) with `#print axioms`. |
| `RelationalDecompositions` | `RelationalDecompositions.lean` | Constructive 0NF parse-soundness, decidable FD soundness, `fd_implies_mvd`, Heath (1971) FD binary lossless join, and Fagin (1977) MVD binary lossless join (`NF-07`). Core `import Init`, zero axioms across all 7 printed theorems. |
| `ClassicalThreeNf` | `ClassicalThreeNf.lean` | Constructive Codd/Zaniolo 3NF equivalence (`obl.3nf.zaniolo_membership`), EKNF/BCNF subsumption via FD minimization (`obl.eknf.subsumption_of_3nf`), and concrete `R(Student, Course, Instructor)` strict 3NF-not-BCNF separation witness (`NF-37`). Imports `RelationalDecompositions` only; zero `sorry`, zero axioms on all 29 public theorems. |
| `BqnfSignPacket` | `BqnfSignPacket.lean` | 5-way exhaustive routing on `SignPacketMetrics`. |
| `SwitchingNormalForm` | `SwitchingNormalForm.lean` | General F2 spanning-forest switching normal form (`T1`–`T5`: soundness, idempotence, completeness, chord bijection/count, cycle-parity obstruction criterion). |
| `SnfRetirement.BqnfSlice` | `SnfRetirement/BqnfSlice.lean` | Coboundary exactness, 3-cycle circulation obstruction, declared-face nilpotence `d1 ∘ d0 = 0`, and independent grouped integer `SUM`. |
| `SnfRetirement.ExternalBqnf` | `SnfRetirement/ExternalBqnf.lean` | Repair group laws, circulation repair invariance, scalar-mean report insufficiency under insertion, `(SUM, COUNT)` extension soundness, and balanced-defect nonzero-potential witness. |
| `SnfRetirement.PassageAndFaceContracts` | `SnfRetirement/PassageAndFaceContracts.lean` | `OWE-7100`..`7103` (AONF passage contracts over `Aleph.«1.1.0.0.137.PrimitivePassage»`) and `OWE-7302` (declared triangle `d1 ∘ d0 = 0`), with `#print axioms`. |
| `SnfRetirement.SixNf` | `SnfRetirement/SixNf.lean` | Semantic 6NF trivial join-dependency characterization and maximal-proper projection reduction (`OWE-7005`), with `#print axioms`. |
| `SnfRetirement.SixNfDomains` | `SnfRetirement/SixNfDomains.lean` | Finite-countermodel faithfulness interpretation and singleton-domain failure of 6NF (`OWE-7005`), with `#print axioms`. |
| `AlephIR` | `AlephIR.lean` | Promoted from `atlas/ANA-057-NORMAL-FORMS/lean4/AlephIR.lean` (`NF-16`): constructive canonicalizer, master normal form, finite kernel-refinement decoder, BQNF update congruence, extremum/quantile routing, certificate/authority separation. `import Init` only, `#print axioms` recorded for all 17 public theorems. |
| `FinitePipelineLaws` | `FinitePipelineLaws.lean` | Finite laws matching `src/normal_forms/` invariants: authority non-escalation, token conservation, generalized protected-determinant refusal, ASRF refusal cases, observer/subsumption preorders, inductive functional-list decoder soundness, Option-returning watermark transition, 7-level wiring terminal semilattice (`join_comm`/`join_assoc`/`join_idem`/`join_preserve_left`), ledger tamper/unsealed refusal, classical demarcation, single-edge sign-switch composition, and grouped region-sum cons laws. |
| `CoverageRegister` | `CoverageRegister.lean` | Accounting register: 38 Rust modules + 121 index contracts + 62 obligation rows (60 `obl.*` + 2 `bqnf.obligation.*`) = 221 entries (`29` `MECHANIZED_CANONICAL`, `1` `MECHANIZED_SIBLING_ALEPH`, `57` `TESTED_RUST_ONLY`, `134` `OPEN`). The register itself discharges no theorem. |

## Boundary Rules

- `fm/lean/NormalForms/` is the canonical owner. `atlas/ANA-057-NORMAL-FORMS/lean4/AlephIR.lean` is retained only as frozen historical staging provenance and must not diverge or be treated as canonical.
- Do not add `sorry`, `admit`, custom `axiom`, or `native_decide` here; draft experiments belong in `atlas/ANA-057-NORMAL-FORMS/lean4/` until they clear the promotion gate.
- Cross-reference sibling canonical Lean modules (such as `fm/lean/Aleph/NormalForm.lean` for A04–A07 hitting-profile normal form) instead of copying them.

