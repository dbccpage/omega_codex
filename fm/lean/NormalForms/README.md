# Canonical Normal Forms Lean 4 Home (`fm/lean/NormalForms`)

**AuthorityEffect:** None. `certified_implies_authorized: false`.

This directory is the **single canonical Lean 4 home** for [`ANA-057-NORMAL-FORMS`](../../../atlas/ANA-010-NORMAL-FORMS/paper_claim_ledger.md).

## Package & Toolchain

- **Lake manifest:** [`fm/lean/lakefile.toml`](../lakefile.toml) (`[[lean_lib]] name = "NormalForms"`, `srcDir = "NormalForms"`)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0` ([`fm/lean/lean-toolchain`](../lean-toolchain))
- **Build command (cwd `fm/lean`):**
  ```powershell
  lake build NormalForms
  ```
- **Flat YAML contract estate:** [`atlas/ANA-010-NORMAL-FORMS/normal_forms/`](../../../atlas/ANA-010-NORMAL-FORMS/normal_forms/root_normal_forms_index.yaml) (0 subfolders, 76 flat files)

## Canonical Modules

| Module | File | Role & Scope |
| --- | --- | --- |
| `NormalFormsCore` | `NormalFormsCore.lean` | Core meta-schema, 16 canonical terminals, authority fence, BCNF→3NF checker implication, BQNF routing & extremum/quantile checks, observer freshness preorder, C4 orthogonality identity, BSS-NF single-edge elimination, MIC-NF pair cancellation, ZFNF integer gap check, EQNF 2×3 kernel invariance, chase row monotonicity. Imports `Aleph.«0.0.0.0.4.Refinement»`. |
| `FiniteNormalFormObligations` | `FiniteNormalFormObligations.lean` | Named obligation re-exports `OWE-4368` through `OWE-4377` referencing `NormalFormsCore`. |
| `NormalFormLaws` | `NormalFormLaws.lean` | Integral cochain and F2 triangle normal-form laws (soundness, idempotence, completeness, odd-triangle switching obstruction) with `#print axioms`. |
| `RelationalDecompositions` | `RelationalDecompositions.lean` | Constructive 0NF parse-soundness, decidable FD soundness, `fd_implies_mvd`, Heath (1971) FD binary lossless join, and Fagin (1977) MVD binary lossless join (`NF-07`). Core `import Init`, zero axioms across all 7 printed theorems. |
| `ClassicalThreeNf` | `ClassicalThreeNf.lean` | Constructive Codd/Zaniolo 3NF equivalence (`obl.3nf.zaniolo_membership`), EKNF/BCNF subsumption via FD minimization (`obl.eknf.subsumption_of_3nf`), and concrete `R(Student, Course, Instructor)` strict 3NF-not-BCNF separation witness (`NF-37`). Imports `RelationalDecompositions` only; zero `sorry`, zero axioms on all 29 public theorems. |
| `ClassicalHigherSpectrum` | `ClassicalHigherSpectrum.lean` | Higher classical spectrum inclusions (`SKNF -> RFNF -> ETNF -> 4NF -> BCNF`, `6NF -> 5NF`, `DKNF -> 5NF`, `dknf_fd_fragment_iff`), parity SKNF-not-5NF witness, SJT 3NF-not-BCNF witness, and Schek & Scholl `nf2_nest_unnest_pnf` (`NF-38`). 15 public theorems, 0 warnings, 0 `Classical.choice`. |
| `CochainHodgeAndFsp` | `CochainHodgeAndFsp.lean` | `ExactRat` equivalence, WIR lossless bridge, GBQNF witness routing, MSS-N `K0` nilpotence, rational quotient idempotence, sign-switch involution/composition, Hodge orthogonality & uniqueness (`dhnf_decomposition_unique`), 2-simplex boundary nilpotence, BSS-NF walk holonomy & odd-cycle obstruction, and MIC-NF involution cancellation (`NF-39`). 21 public theorems, 0 warnings, 0 `Classical.choice`. |
| `DerivationAndRuntimeContracts` | `DerivationAndRuntimeContracts.lean` | Authority firewall, PFNF base identity, EQNF quotient factor uniqueness, `CODA_MUR` refusal laws, TBNF alphabet size 38, MSS-N level `-1` empty-string refusal, ASRF self-cert refusal, LLNF length reconstruction, `PDNF`/`APNF`/`RPNF`/`IRNF` obligations, LLM turn payload v1, immune gate, SQL student progression, additive insert delta, and byte-level 92-contract stem check (`NF-40`). 32 public theorems, 0 warnings, 0 `Classical.choice`. |
| `BqnfReturnRouting` | `BqnfReturnRouting.lean` | Seven unique return-routing theorems promoted from retired `SimplexNf/ExternalBqnf.lean` (`NF-41`). 7 public theorems, 0 warnings, 0 `Classical.choice`. |
| `BqnfSignPacket` | `BqnfSignPacket.lean` | 5-way exhaustive routing on `SignPacketMetrics`. |
| `SwitchingNormalForm` | `SwitchingNormalForm.lean` | General F2 spanning-forest switching normal form (`T1`–`T5`: soundness, idempotence, completeness, chord bijection/count, cycle-parity obstruction criterion). |
| `SnfRetirement.BqnfSlice` | `SnfRetirement/BqnfSlice.lean` | Coboundary exactness, 3-cycle circulation obstruction, declared-face nilpotence `d1 ∘ d0 = 0`, and independent grouped integer `SUM`. |
| `SnfRetirement.ExternalBqnf` | `SnfRetirement/ExternalBqnf.lean` | Repair group laws, circulation repair invariance, scalar-mean report insufficiency under insertion, `(SUM, COUNT)` extension soundness, and balanced-defect nonzero-potential witness. |
| `SnfRetirement.PassageAndFaceContracts` | `SnfRetirement/PassageAndFaceContracts.lean` | `OWE-7100`..`7103` (AONF passage contracts over `Aleph.«1.1.0.0.137.PrimitivePassage»`) and `OWE-7302` (declared triangle `d1 ∘ d0 = 0`), with `#print axioms`. |
| `SnfRetirement.SixNf` | `SnfRetirement/SixNf.lean` | Semantic 6NF trivial join-dependency characterization and maximal-proper projection reduction (`OWE-7005`), with `#print axioms`. |
| `SnfRetirement.SixNfDomains` | `SnfRetirement/SixNfDomains.lean` | Finite-countermodel faithfulness interpretation and singleton-domain failure of 6NF (`OWE-7005`), with `#print axioms`. |
| `NormalFormsAlephIR` | `NormalFormsAlephIR.lean` | (Lake module renamed from `AlephIR` in ALEPHIR_REFACTOR_006 to end the clash with the `AlephIR` library; `namespace AlephIR` unchanged.) Promoted from `atlas/ANA-057-NORMAL-FORMS/lean4/AlephIR.lean` (`NF-16`): constructive canonicalizer, master normal form, finite kernel-refinement decoder, BQNF update congruence, extremum/quantile routing, certificate/authority separation. `import Init` only, `#print axioms` recorded for all 17 public theorems. |
| `FinitePipelineLaws` | `FinitePipelineLaws.lean` | Finite laws matching `src/normal_forms/` invariants: authority non-escalation, token conservation, generalized protected-determinant refusal, ASRF refusal cases, observer/subsumption preorders, inductive functional-list decoder soundness, Option-returning watermark transition, 7-level wiring terminal semilattice (`join_comm`/`join_assoc`/`join_idem`/`join_preserve_left`), ledger tamper/unsealed refusal, classical demarcation, single-edge sign-switch composition, and grouped region-sum cons laws. |
| `ClassicalRelationalClosure` | `ClassicalRelationalClosure.lean` | Classical relational and schema-totality closure (`NF-43`): 1NF/2NF/BCNF/4NF/5NF obligations, Darwen–Date–Fagin (2012) `5NF -> ETNF` under `DomainCardWitness` plus `unit5nfNotEtnfSchema`, schema-level `4NF ⊄ ETNF` (`cyclicSchema`) and `ETNF ⊄ 5NF` (`paritySchema`), NF2 reverse direction, Bucket C scoped DKNF and schema totality. 66 public theorems; 100% `#print axioms`; axioms none or `[propext]` only. |
| `BqnfSpanningForestExactness` | `BqnfSpanningForestExactness.lean` | Finite-graph integer BQNF (`NF-44`): Bucket C scoped boundary exactness and repair soundness, pinned K0 specialization, section 13.3 nilpotence bridge, receipt unverified firewall. 35 public theorems; 100% `#print axioms`. |
| `SimplicialBoundaryHomology` | `SimplicialBoundaryHomology.lean` | GBQNF and simplicial homology (`NF-45`): Stokes nilpotence, coboundary repair soundness, simplicial face identity for all `k`, Bucket C scoped Euler-Poincare. 19 public theorems; 100% `#print axioms`. |
| `AlephObligationBridges` | `AlephObligationBridges.lean` | Aleph bridges and derivation obligations 19-32 (`NF-46`): upstream bridges to `PrimDiff`/`PointedRelations` where present, local finite-carrier discharges where absent, `bool_irrefl_symm_implies_cotrans`, transitivity-vs-cotransitivity separations (`neq_not_trans`, `dir01_trans`/`dir01_not_cotrans`), and isomorphism-invariant `tied_minimizers_non_isomorphic` on `Fin 4`. Obligation 33 stays open (statement in `BoxedLawsStatement.lean` under `NF-48`). 77 public theorems; 100% `#print axioms`. |
| `BoxedLawsStatement` | `BoxedLawsStatement.lean` | Lean statement of the two boxed laws of S(n) (`NF-48`, TFQ-0510 missing obligation): `SnTower` with declared parameters, `BoxedLawOne` / `BoxedLawTwo` / `BoxedLaws` as named propositions, a model of both laws, one violation of each law, independence of the two laws, and the provenance-list form as a Law-1 instance. The laws are stated, not established as theorems; `obl.narnf.boxed_law_two` stays open. 11 public theorems; 100% `#print axioms`. |
| `PermissionSoundnessStatement` | `PermissionSoundnessStatement.lean` | Statement for `obl.efnf.permission_soundness_precondition` of `nf.security.efnf` (`NF-49`): `PermissionSound` on terms of a policy, a decision time and a view adapter. The masked view satisfies it. The identity view, a constant view, and a view masked with the data-time policy do not. Commutation and permission soundness are independent. The obligation stays open because it is checked per adapter. 6 public theorems; 100% `#print axioms`. |
| `RuntimeSecurityAndMotionLaws` | `RuntimeSecurityAndMotionLaws.lean` | Runtime, security, motion, sheaf and exact-rational LP laws (`NF-47`): fixed contract IDs (`nf.security.efnf`, `nf.motion.horizon_emission`), noninterference-derived `SoundProjection`, scoped ASCNF gluing, MSSN off-image/report-collapse obstruction, rent/firewall/void laws, HENF type-level authority fence, scoped LRBNF locality, scoped ZFNF `MatrixShape`/`WellShapedLP` weak duality and worked LP witnesses. 82 public theorems; 100% `#print axioms`. |
| `CoverageRegister` | `CoverageRegister.lean` | Accounting register: 42 Rust modules + 121 index contracts + 62 obligation rows (60 `obl.*` + 2 `bqnf.obligation.*`) = 225 entries (`117` `MECHANIZED_CANONICAL`, `1` `MECHANIZED_SIBLING_ALEPH`, `37` `TESTED_RUST_ONLY`, `70` `OPEN`; 56 of 62 obligations mechanized, 6 open). The register itself discharges no theorem. |

## Boundary Rules

- `fm/lean/NormalForms/` is the sole canonical Lean 4 owner. The former staging directory `atlas/ANA-057-NORMAL-FORMS/lean4/` was retired and deleted in `v0.7.0`.
- Do not add `sorry`, `admit`, custom `axiom`, or `native_decide` here.
- Cross-reference sibling canonical Lean modules (such as `fm/lean/Aleph/NormalForm.lean` for A04–A07 hitting-profile normal form) instead of copying them.

