# EPIC000 — Aleph, AlephIR, and WDP Fusion (Master PMO Dossier)

**PMO ID:** `EPIC000`  
**AuthorityEffect:** None  
**Priority** — First. Start with A1. Each numbered phase below is one implementation PR. Jeremy decides merges. No swarm is required.

**Status** — Plan only. [Muse’s review](EPIC000_EPIC001-concerns-and-dissent.md) at `a4bf3c2e7` and the EPIC files on `b04d2b59c` match. A local prototype informed the acceptance tests. No prototype code, implementation approval or completed phase is implied by this document. Re-pin main before dispatch. The Python owner paths below reflect the merge of #1710 at `379236e09`.

**Review ledger** — The [772-row TSV](aleph_wdp_fusion_review_ledger.tsv) owns the file rows.

**LFIR references at the review pin** — [lfir_rf_mapping.md](https://github.com/dbccpage/omega_codex/blob/a4bf3c2e781c0f84b1f01f70352121069f2bed5d/omega_engine/alephir/documentation/lfir_rf_mapping.md) · [lfir_stage_ab_inventory.md](https://github.com/dbccpage/omega_codex/blob/a4bf3c2e781c0f84b1f01f70352121069f2bed5d/omega_engine/alephir/documentation/lfir_stage_ab_inventory.md)
**Executable finite core:** [src/aleph](../../../src/aleph) · [AlephCheckMain.lean](../../../atlas/ANA-000-ALEPH/lean4/AlephCore/AlephCheckMain.lean)  
**Wording rule:** Use **terms** (`Terms`, `holds_on`, `supplies_terms`) rather than "admission" for contextual conditions.

---

## 1. Muse implementation brief

**First useful result** — Give the existing Aleph checker a WDP proof or countermodel, keep the exact verdict, and retrieve the checked declaration and its dependencies through Aleph IR. A3 delivers this runnable path. A4 tests whether it helps on a new problem. Inventory cleanup can wait.

| PR | Scope | Dependency | Evidence needed for review |
| --- | --- | --- | --- |
| A1 | WDP finite Horn inputs into the Aleph checker | None | Five checked statements, two positive controls and six refusals |
| A2 | Reconcile Lean export receipts in Python | Use merged [#1710](https://github.com/dbccpage/omega_codex/pull/1710) | Real exporter passes, malformed receipts fail |
| A3 | One local command from Lean through Rust and back to the caller | A1 and A2 | Both verdicts and their dependencies in a fresh index |
| A4 | One held-out mathematical problem and its counterexample | A3 | Independently checked answers, costs and failure cases |
| A5 | Migrate one actual consumer | A3 and a named caller | Before/after behavior on the same inputs and a passing caller build |

### A1. Preserve the meaning of WDP certificates

Use the two existing [WDP](../../../fm/lean/Math/WitnessedDifference/ExecutableReasoning.lean) and [Aleph](../../../fm/lean/Aleph/1.1.3.0.1.ExecutableReasoning.lean) implementations. Their different namespaces give them distinct theory, rule and certificate types. Register the WDP sources in `fm/lean/lakefile.toml` and put the translation in `fm/lean/AlephIR/WdpReasoning.lean`. Keep both existing implementations intact.

- **Statement** — Derivability in the WDP theory is equivalent to derivability in its translation. Aleph acceptance of a translated proof implies WDP derivability. Aleph acceptance of a translated countermodel implies WDP non-derivability. For each checker prove Boolean verdict equality for **every** input, including rejection.
- **holds_on** — TFQ-0691 and TFQ-0702, finite Horn theories on indexed atoms. Preserve atom order, facts, rule order, premise references and model values. Translate the theory and goal inside each certificate independently of those requested by the caller.
- **Status** — Proposed targets in `AlephIR.WdpReasoning` are `derivable_iff`, `proof_sound`, `countermodel_sound`, `proof_agrees` and `countermodel_agrees`.
- **Counterexample** — Overwriting a certificate’s goal with the requested goal can turn a mismatched certificate into a successful replay. A check that only exercises valid proofs misses the error.
- **Evidence** — From `fm/lean`, run `lake build AlephIR.WdpReasoning` and `lake env lean ../../omega_engine/alephir/tests/WdpReasoningChecks.lean`. Include `#print axioms` for every target. The Lean 4.35.0 prototype used `propext` and `Quot.sound` for each. Stop on a placeholder, new axiom, unexpected choice or Mathlib dependency.

Use atoms 0–3, fact 0 and ordered rules [0] → 1 and [0,1] → 2. Accept the proof of 2 and the countermodel [true,true,true,false] for 3. Reject separately a proof with swapped final premise references, wrong embedded goal or changed theory, and a model with wrong embedded goal, changed theory or a false value at 2. Keep the requested theory and goal fixed during each mutation.

### A2. Fix the receipt contract at the reader

[Lean emits](../../../fm/lean/AlephIR/ExportIR.lean#L219) `aleph_ir.export_receipt/v1`. [Python expected](../../../omega_engine/alephir/aleph_ir/domain/export_receipt.py#L11) `aleph_ir.domain.export_receipt/v1`. In a local run the declarations arrived while Python counted zero receipts. Preserve Lean’s wire value, define it once in Python and use it in the builder and all readers. At merged main `379236e09` the mismatch remains in `domain/export_receipt.py` and `infrastructure/corpus_export.py`. Use the split `corpus_oleans`, `corpus_export` and `corpus_shards` owners as needed. Keep the former `corpus_pipeline.py` retired. Recheck the actual branch before editing. If an existing PR already satisfies A2, cite that PR and its tests instead of opening a duplicate.

Run a real `lean --run AlephIR/ExportIR.lean --pairs` batch on matching compiled modules. Require exactly one receipt per artifact with the correct module identity, proof policy, complete status and emitted count. Test missing, duplicate, wrong-schema, wrong-module, count-mismatched and truncated receipts. Each must block a successful run. Attach the failing baseline and the corrected output. Keep Python restructuring out of this PR.

### A3. Demonstrate the complete path without a swarm

Expose a single replay command with a nonzero failure exit and a JSON summary. Proposed invocation from the repository root follows.

```sh
cargo build --locked --manifest-path src/alephir/Cargo.toml --bin aleph-ir
(cd omega_engine/alephir && python -m aleph_ir.entrypoints.wdp_reasoning)
cargo test --locked --manifest-path src/alephir/Cargo.toml
(cd omega_engine/alephir && python -m unittest discover -v -s tests)
```

Build the two source modules on each side plus the bridge under the same pin. Run the A1 controls. Export with proof bodies and ingest into a fresh SQLite database through the Rust binary. Reconcile exported and inserted counts per module. Query both soundness results for the WDP derivability type and Aleph checker soundness dependencies. Query both agreement results for both checker names. Fail if a required edge is absent, ambiguous, stale, truncated or supplied by a different build. Break one dependency in a test and require failure. Record name matches as retrieval evidence. Lean remains responsible for theorem checking.

The local prototype reconciled five receipts and indexed 484 declarations. This count depends on the compiled sources. Never hard-code it as the pass condition. Report excluded tests and baseline failures separately. For historical ALEPH-IR-006 custody, the raw records are in Git at `c7b46d4fdde2425eb8bc3739d69e4c575e512b31:fm/aleph_ir/research/aleph_ir_006`. Preserve the original bytes.

### A4. Test usefulness on unseen work

Before tuning, freeze one previously unused problem within the declared fragment, its exact formal statement, a deliberately false variant and an independent reference answer. Name who selected it and record the input digests. Use one process without a swarm. Compare the unassisted WDP checker and the integrated path on the same inputs, hardware and budget. Separate generating a candidate from checking a supplied certificate. Report verified results, refusals, timeouts, wall time, memory and manual steps. Every problem stays in the denominator. If the proposed problem cannot be expressed, report the missing representation and stop there. A comparison with OpenAI requires an identified public result under comparable terms. One example cannot establish general parity.

### A5. Move one caller only after proof and replay

Identify a live caller and its owner. The [existing Rust example](../../../code/rust/tests/port/standalone_calculi.rs#L940) supplies test inputs. Verify Cargo actually discovers the selected test. Explain signed Rust indices versus Lean naturals, including out-of-range cases. Run the same accepted and rejected inputs before and after migration and rebuild the caller. With no live caller or a behavioral difference, leave source ownership unchanged. Keep further moves in the backlog.

### Review rules for every phase

Use one PR titled `EPIC000 A<n> — <result>` per phase. Re-pin main, check open overlaps and name the exact base and head. If stacking, declare the parent PR and show only this phase’s diff. Include the changed owners, proposed claim, terms, raw command output, versions, exit codes, executed counts, skipped cases, a failing control and remaining limits. A reviewer should be able to reproduce the main result from a clean checkout. After a change to the head, recheck affected inputs. Fix failures in the same PR. A zero-test run, green lint alone or a self-reported pass cannot close a phase.

Hashes, paths and typed expression matches nominate candidates. Compare hypotheses, conclusions, dependencies and caller behavior before consolidation. No file removal, bulk absorption, new vocabulary, unrelated sweep or automatic merge. Record a Lean target or label prose SOURCE_REPORTED. Keep one heavy build active at a time. [EPIC001](EPIC001_moscow_govt_sap_cogops_plan_v002.md) has independent releases and no dependency on this work.

### Open research obligation

[Witnessed choice](../../../experiments/006_below_above_outside_lean/aleph_and_witnessed_choice.md) asks for one fixed successful program and, for each admissible competitor ψ, a possibly different pair with equal ψ reports and unequal demanded answers. The two-bit `varyingPairs` example rules out interchanging those quantifiers. Applying `O_blocks_factors` to a supplied pair leaves the construction of the pair for each ψ open. File counts, checker agreement and LFIR levels do not discharge this obligation. It does not block the integration.

### LFIR Schema & Stage A+B Resource Constraints (Mandatory)
Use the two pinned LFIR documents linked above. The live Python tree changed in #1710.
- Classify declaration-level outcomes strictly with existing `R0–R5` / `F01–F14` mappings and `distinction_contract.py` `STATUSES` (no third status language; `UNDERDETERMINED` ≠ `OPEN`; `F04`/`F06`/`F07` do **not** establish `F10` without a Stage I/J search residue).
- Keep `fm/lean/Aleph/AlephExternal/` Phase 2 `Finset` residue (`201` `.lean`, `82` chain files, `50` using `Finset`) fenced as a separate core-only `FSet` port commission (`F04`/`F06`, never `F10`).
- Preserve Stage C–N coverage denominators (`files(X, P)`, `decls(X, P)`): failed elaborations stay in the denominator as `F02`/`F03`, never excluded.
- Note that the Python engine recorded as `omega_engine_one_aleph_ir/` at pin `6fa8c1ce` now lives at `omega_engine/alephir/`; The earlier count of 524 tests belongs to the inventory pin. Report the current suite size and skips separately.

### Required Verification & Stopping Conditions
- Stop and report if: any SHA-256 differs from `DELETION_LEDGER.md`, a Lean move introduces a `Mathlib` or unexpected `Classical.choice` dependency into `fm/lean/Aleph`, or any Lean↔Rust differential case diverges.
- Record exact commands, toolchain versions, exit codes, axiom footprints (`#print axioms`), and the 4-part Claim Hygiene summary (supports / does not support / narrowest defensible claim / next test needed) in the PR/handoff receipt.
- Do not push directly to `origin/main` or merge without explicit human instruction.

---

## 2. Primitive dependencies and scope

`Mark` imports `PreMark` and uses `PreMark.representation` in `Mark.only_read`. The statement of `PreMark.possible` is `(∃ r : Read S, Natural r) ↔ Nonempty S`. It identifies the obstruction on an empty carrier. The reader requires a supplied token. `MinusOne` is a parallel model with supplied tokens, roles, polarity and glue. Its relation to the chain remains open. `Fence` belongs to the paper-side model pending review.

| Component | Source | Content | Boundary |
| --- | --- | --- | --- |
| `Aleph.PreMark` → `Aleph.Mark` | `fm/lean/Aleph/0.0.0.0.0.PreMark.lean`, `0.0.0.0.0.Mark.lean` | Polymorphic reader `Read S := (X : Type) → (S → X) → X`, Yoneda `Natural r`, `noAnonymousChoice` on `Bool`, `no_empty_reader` on `Empty`; inhabited `Mark` (`Unit`) vs `EmptyCarrier` (`Empty`). | Does not imply confrontation (`MinusOne`) or obstruction pairs (`Mark` has no distinct pair). |
| `Aleph.MinusOne` | `fm/lean/Aleph/0.0.0.0.0.MinusOne.lean` | Port-linked polarized confrontation (`Tok`, `Role.adm \| .dem`, `Polarity.hit \| .miss`, `Glue`, `LocusEq`, 4-tier gluing, Lawvere self-pairing, `bitConfrontation` bridge). | Does not supply a `PreMark` reader on its own terms. |
| `AlephCore.Fence` | `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` | 12-encoding refusal boundary (`Refused` [33 tags], `Encoding` [12 variants], `exposed`, `minExposure = 2`, `exposure_at_least`, `nothing_follows`). | Records host-floor exposure; introduces no continuation. |

Related kernel declarations

- `fm/lean/Aleph/0.0.0.0.1.Relation.lean` (`On`, `ofComparison`, `SameAt`, `Irrefl`, `Witnessed` = **WIR**)
- `fm/lean/Aleph/0.0.0.0.2.Reports.lean` (`Report`, `Demand`, `SameByReport`, `Occasion.alpha \| .omega`)
- `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` (`O`, `Cert`, `Factors`, `FiberConstant`, `O_blocks_factors`, `RelWitness`, `realized_fiber_decode_iff`)
- `fm/lean/Aleph/0.0.0.0.4.Refinement.lean` (`Joint`, `joint_adequate`, `joint_least`)
- `fm/lean/Aleph/0.0.0.0.5.AuthIncompleteness.lean` (`FactorsThrough`, `Adequate`, `split_fiber_blocks_total_authorization`)
- `fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean`, `0.0.0.0.7.CriterionRetention.lean`, `0.0.0.0.8.GenerativeReconstruction.lean`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean` (`Kernel.finDecode`, `Dual.Words.norm`, `Dual.Cycle.certifyGluing` / `GluingReceipt`)

Use **terms** (`Terms`, `holds_on`, `supplies_terms`) rather than "admission" for contextual conditions, and keep `AuthorityEffect: None`.

---

## 3. Verified Repository File & 10-Term Inventory

### 3.1 Subsystem File Inventory

### Aleph

- `src\aleph` — **new standalone Rust crate** (`aleph` lib + `aleph-check` binary, finite mirror of `fm\lean\Aleph\0.0.0.0.*` and `AlephCore\1.0.Core.lean`; note `src\aleph\ir\target\` holds stale build output only with zero `.rs` sources)
- `src\omega_engine\alpha_engine` — depends on `wdp::primitives` (duplicate entry removed)
- `src\omega_engine\lifts`
- `src\omega_engine\terminalizers\pointed_classifier.rs`
- `fm\lean\Aleph` (canonical flat zero-Mathlib Lean core, including `fm\lean\Aleph\OmegaCodex`)
- `fm\lean\Math\OmegaCodex` (byte-identical duplicate of `fm\lean\Aleph\OmegaCodex`; staged in Tranche 1 `DELETION_LEDGER.md`)
- `fm\lean\Math\Owe200`
- `fm\lean\Math\Owe3095`
- `fm\lean\Math\ProjectionObstruction\AlephBridge.lean`
- `fm\lean\Math\ProjectionObstruction\AlephMathlibBridge.lean`
- `fm\lean\Derivations\Owe200` (duplicate line removed)
- `code\rust\wdp\genesis_bridges`
- `code\rust\wdp\genesis_report_runtime`
- `code\rust\wdp\fixtures\genesis_derivation`
- `code\rust\core\ooutwire_primitives` (74 `.rs` files; overlaps `src\omega_engine\wdp\primitives`)
- `code\rust\wdp\genesis_*.rs` (25 top-level `.rs` files) and `src\omega_engine\wdp\genesis_*.rs` (24 top-level `.rs` files)

**Paper & Atlas:**

- `atlas\ANA-000-ALEPH\paper.md`
- `atlas\ANA-000-ALEPH\paper_claim_ledger.md`
- `atlas\ANA-000-ALEPH\paper_change_log.md`
- `atlas\ANA-000-ALEPH\foundational_dag.md`
- `atlas\ANA-000-ALEPH\lean4\AlephCore` (37 Lean files, incl. `AlephCheckMain.lean`)
- `atlas\ANA-000-ALEPH\code` (92 files)
- `atlas\ANA-000-ALEPH\levels` (209 files)
- `atlas\ANA-000-ALEPH\docs` (151 files)
- `atlas\ANA-000-ALEPH\images` (88 files)
- `atlas\ANA-000-ALEPH\archive_historical` (4 files, read-only frozen provenance)
- `atlas\documentation\anomalon_cosmos\canonical_aleph_alignment.md`
- `atlas\documentation\math_aleph_merge\CENSUS_AND_RECEIPT.md`
- `atlas\documentation\math_aleph_merge\DELETION_LEDGER.md`

---

### AlephIR

- `omega_engine\alephir` (renamed from `omega_engine_one_aleph_ir`)
- `omega_engine\alephir\documentation\lfir_rf_mapping.md` (historical reference: LFIR `R0–R5` / `F01–F14` mapping onto existing Aleph IR schema, binding `F10` fence, closure-ledger status alignment)
- `omega_engine\alephir\documentation\lfir_stage_ab_inventory.md` (historical reference: Stage A+B inventory at pins `6fa8c1ce`/`508e3cfb`, `_aleph_tree` JSON/YAML parity census, `AlephExternal/` Phase 2 `Finset` fence, Stage C–N coverage denominators, and 5 Stage C residuals)
- `fm\lean\AlephIR` (`DemandCheck`, `ExportIR`, `KernelCongruence`, `ReconstructIR`, `SubstDemand`; repaired in Stage A+B)
- `src\alephir` (`aleph-ir` Rust crate, 39/39 tests passing)

---

### WDP

- **RandomPaper:** `atlas\paper_1_time.md`
- **Research Program:** `atlas\ANA-004-WDP`
- **Research Paper:** `atlas\ANA-004-WDP\paper.md`
- **Paper Claim Ledger:** `atlas\ANA-004-WDP\paper_claim_ledger.md`
- **Paper Change Log:** `atlas\ANA-004-WDP\paper_change_log.md`
- **WD2 Standalone Package (`experiments\wd2_standalone`, 11 files):**
  - `Census.lean`, `FiniteDistinction.lean` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero `axiom`; compare with `fm\lean\Aleph\1.1.0.0.198.FiniteDistinction.lean` and `FiniteDistinctionAlephCheck.lean`)
  - `wd2_change_log.md`, `wd2_claim_ledger.md`, `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md`, `wd2_finite_distinction_carriers.md` (note: missing from `atlas\ANA-004-WDP\docs\01_substantiated\`, which holds `.tex` + companion docs)
  - `witnessed_reasoning_calculus.md`, `witnessed_reasoning_execution.md`
  - `code\deposit_paths.py`, `code\finite_distinction.py`, `code\tests\test_proved_rows.py`
- **Lean Reasoning Files (170 in-scope tracked `.lean` + 2 excluded external false positives):**
  - Canonical `fm\lean\Aleph` owners (4 + adjacent `1.1.3.0.3.RefinementAxioms.lean`): `1.1.0.0.20.EngineReasoningGates.lean`, `1.1.3.0.0.WitnessedReasoning.lean`, `1.1.3.0.1.ExecutableReasoning.lean`, `1.1.3.0.2.ReasoningAxioms.lean`
  - Triple-copied duplicates to unify onto `fm\lean\Aleph\1.1.3.0.*`: `fm\lean\Math\WitnessedDifference\{WitnessedReasoning,ExecutableReasoning}.lean` (2) and `atlas\ANA-300-TFQM\lean4\{WitnessedReasoning,ExecutableReasoning,ReasoningAxioms,RefinementAxioms}.lean` (4)
  - `fm\lean\Math\Reasoning\` (96 files: top-level + `GradeOne\` + `GradeTwo\`; scan: 0 `Mathlib`, 0 `Classical.choice`, 0 `sorry`, 0 `axiom`)
  - `fm\lean\Derivations\Reasoning\` (49 files: `AgentFour\` + `GradeOne\` + top-level; scan: 0 `Mathlib`, 0 `sorry`, 0 `axiom`; 1 `Classical.choice` substring match in `AgentFour\FiniteReaders.lean:104` is an axiom-audit check string, not a dependency)
  - Downstream paper scopes (keep paper-scoped; fix stale link): `atlas\ANA-006-COGOPS\000_relational_reasoning_and_rsi_impossibility\lean4\` (15 files, contains `EmbeddedLimits.lean` — target for stale `fm\lean\lakefile.toml:989`) and `atlas\ANA-200-SR-GR\lean4\Reasoning\WalkHolonomy.lean` (1 file)
  - Excluded external substring false positives (2): `fm\lean\External\cslib-frontier-main\...\Reasonable.lean`
- **Rust Reasoning Files (40 tracked `.rs` files):**
  - Active `code\rust\` ↔ `src\omega_engine\` mirrors (21 files): `reasoning_kernel.rs`, `witnessed_reasoning.rs` (+ distinct `code\rust\wdp\standalone_calculi\witnessed_reasoning.rs`, 860 lines / 46 pub items, zero overlapping top-level names with root `witnessed_reasoning.rs`), `witnessed_reasoning_replay.rs`, `examples\witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, and 7 reasoning test files
  - Archive duplicate in review: `src\review\reasoning__mcts.rs` (SHA `14d927231896`, byte-identical to archived `mcts.rs`)
  - Frozen archive (13 files under `0_omega_engine_archive\omega_engine_v0.0.2\ascent\engine\reasoning\*`) and downstream `atlas\ANA-006-COGOPS` companion Rust files (5 files) — keep read-only/paper-scoped
- **Paper Docs:** `atlas\ANA-004-WDP\docs` (86 files, incl. `WDP_DERIVATION_DAG.md`)
- **Paper Lean4 Files:** `atlas\ANA-004-WDP\lean4\WitnessedDifference` (12 files — 11 direct `import Mathlib`, 1 transitive via `EmpiricalModel.lean`; keep fenced outside zero-Mathlib `fm\lean\Aleph`)
- **Canonical Lean4 Files:**
  - `fm\lean\Math\Imported` (6 files)
  - `fm\lean\Math\WitnessedDifference` (297 `.lean` files on disk)
- **Paper Rust/Python Files:** `atlas\ANA-004-WDP\scripts` (Status - Incomplete)
- **Canonical Rust/Python Files:**
  - `code\rust\core\ooutwire_primitives`
  - `code\rust\core`
  - `code\rust\wdp` (contains DDC, Prime Algos, and `genesis_*.rs` belonging in Aleph/AlephIR or archive)
  - `code\python\ddc` (DDC in Python)
  - `src\omega_engine\wdp` (incl. `primitives\` and `genesis_*.rs`)
  - `src\omega_engine\wdp_action_host`

---

### 3.2 Repo-Wide Term Inventory (12 Canonical Roots)

Roots scanned: `src`, `code/rust`, `fm/lean/Aleph`, `fm/lean/AlephIR`, `fm/lean/Math/WitnessedDifference`, `fm/lean/Math/Imported`, `fm/lean/Math/OmegaCodex`, `fm/lean/Derivations`, `atlas/ANA-000-ALEPH`, `atlas/ANA-004-WDP`, `atlas/documentation`, `omega_engine`.

| Term | Files Matched | Top Directory Groups |
| --- | ---: | --- |
| `alpha_engine` | 21 | `atlas/ANA-000-ALEPH/docs`: 6, `src/omega_engine/alpha_engine`: 6, `src/omega_engine/tests`: 4, `atlas/ANA-004-WDP/docs`: 1, `atlas/ANA-004-WDP/paper_claim_ledger.md`: 1, `atlas/documentation/claims_and_dag`: 1 |
| `Aleph` | 1,212 | `fm/lean/Aleph`: 869, `fm/lean/Math`: 76, `atlas/ANA-000-ALEPH/docs`: 40, `fm/lean/Derivations`: 29, `atlas/ANA-000-ALEPH/lean4`: 28, `omega_engine/alephir/tests`: 23 |
| `AlephIR` | 90 | `atlas/ANA-000-ALEPH/docs`: 24, `omega_engine/alephir/aleph_ir`: 13, `omega_engine/alephir/tests`: 9, `omega_engine/alephir/experiments`: 8, `atlas/ANA-000-ALEPH/lean4`: 7, `fm/lean/AlephIR`: 5 |
| `AlephCore` | 60 | `atlas/ANA-000-ALEPH/lean4`: 30, `atlas/ANA-000-ALEPH/docs`: 12, `atlas/ANA-000-ALEPH/archive_historical`: 4, `atlas/ANA-000-ALEPH/anhyp_crosswalk.md`: 1, `omega_engine/alephir/aleph_ir`: 1, `fm/lean/Aleph`: 1 |
| `U0` | 98 | `fm/lean/Aleph`: 43, `atlas/documentation/claims_and_dag`: 15, `code/rust/math`: 7, `code/rust/wdp`: 4, `src/omega_engine/tests`: 4, `src/omega_engine/wdp`: 4 |
| `U1` | 327 | `fm/lean/Aleph`: 263, `src/omega_engine/tests`: 9, `atlas/documentation/claims_and_dag`: 8, `code/rust/math`: 6, `code/rust/wdp`: 4, `code/rust/checks`: 3 |
| `Genesis` | 671 | `code/rust/core`: 95, `fm/lean/Aleph`: 93, `src/omega_engine/wdp`: 78, `atlas/ANA-000-ALEPH/levels`: 55, `src/omega_engine/tests`: 44, `code/rust/wdp`: 33 |
| `Genesis Ongoing` | 94 | `atlas/ANA-000-ALEPH/levels`: 22, `src/omega_engine/tests`: 16, `code/rust/wdp`: 13, `src/omega_engine/wdp`: 11, `atlas/documentation/claims_and_dag`: 10, `atlas/ANA-004-WDP/docs`: 6 (repo-wide incl. `dag/`: 282 files) |
| `Primitive Difference` | 325 | `src/omega_engine/tests`: 48, `code/rust/core`: 33, `fm/lean/Aleph`: 31, `code/rust/checks`: 25, `code/rust/runtime`: 20, `atlas/ANA-000-ALEPH/levels`: 18 |
| `WIR` | 9 | See exact list below |
| `Witnessed Irreflexive Relation` | 26 | See exact list below |
| `WDP` | 1,171 | `src/omega_engine/tests`: 320, `src/omega_engine/wdp`: 226, `code/rust/wdp`: 208, `atlas/ANA-004-WDP/docs`: 62, `code/rust/checks`: 47, `fm/lean/Aleph`: 36 |

### Exact File Paths for `alpha_engine` (21 files)

- `atlas/ANA-000-ALEPH/docs/gen/cosmology_research_projects.md`
- `atlas/ANA-000-ALEPH/docs/gen/cosmology_source_index.tsv`
- `atlas/ANA-000-ALEPH/docs/gen/coverage_ledger.json`
- `atlas/ANA-000-ALEPH/docs/gen/epic_omega_codex_eschaton.md`
- `atlas/ANA-000-ALEPH/docs/gen/meta_theory_deep_research_report.md`
- `atlas/ANA-000-ALEPH/docs/gen/succession_and_duration.md`
- `atlas/ANA-004-WDP/docs/01_substantiated/legacy_observer_inventory.json`
- `atlas/ANA-004-WDP/paper_claim_ledger.md`
- `atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv`
- `src/omega_engine/Cargo.lock`, `src/omega_engine/Cargo.toml`
- `src/omega_engine/alpha_engine/{Cargo.toml,bin/alpha.rs,engine.rs,lib.rs,proposer.rs,receipt.rs}`
- `src/omega_engine/tests/alpha_engine/{crosscheck.rs,driver_a.rs}`
- `src/omega_engine/tests/omega_contracts/math_contract_gate.rs`
- `src/omega_engine/tests/omega_woland/providers/post_caller_census.rs`

### Exact File Paths for `WIR` (9 files)

- `atlas/ANA-000-ALEPH/code/sn_single.py`
- `atlas/ANA-000-ALEPH/code/tests/test_sn_single.py`
- `atlas/ANA-000-ALEPH/docs/gen/03_what_is_primitive.md`
- `atlas/ANA-000-ALEPH/docs/gen/glossary.md`
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- `atlas/documentation/claims_and_dag/atlas_claim_map.yaml`
- `atlas/documentation/claims_and_dag/reconstruction_open.tsv`
- `fm/lean/Aleph/0.4.4.0.67.InvolutionPrimitiveTrial.lean`
- `src/omega_engine/woland/pinned_derivation_dag_17dab78b.json`

### Exact File Paths for `Witnessed Irreflexive Relation` (26 files)

- `atlas/ANA-000-ALEPH/code/gen/primitive_difference.py`
- `atlas/ANA-000-ALEPH/docs/gen/{03_what_is_primitive.md,cosmology_source_review.md,glossary.md}`
- `atlas/ANA-000-ALEPH/{foundational_dag.md,paper.md}`
- `atlas/ANA-000-ALEPH/lean4/AlephCore/{000_FoundationalEquivalences.lean,7.4.GenesisPrimitives.lean}`
- `atlas/ANA-000-ALEPH/levels/pregen/03_primitive_difference_cut_and_non_transitivity.md`
- `atlas/documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv`
- `atlas/documentation/claims_and_dag/{atlas_claim_ledger.md,atlas_claim_map.yaml,reconstruction_tfqm.tsv}`
- `code/rust/checks/checks_g03/snf_retirement.rs`
- `code/rust/math/information_theory/distinction.rs`
- `fm/lean/Aleph/{0.0.0.0.1.Relation.lean,0.0.0.0.3.Obstruction.lean,0.0.2.0.0.PointedInitiality.lean,0.0.2.3.0.PrimDiff.lean,0.0.2.3.1.PrimitiveCore.lean,0.2.3.1.8.FiberDescentClassifier.lean,0.4.4.0.144.WirPrimitiveChecks.lean,1.1.0.0.119.NineReadings.lean,1.2.0.0.10.PrimitiveContact.lean}`
- `fm/lean/Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference.lean`
- `omega_engine/moscow/govt/anomalon_councils/documentation/lexicon.yaml`

---

### 3.3 Related Research Programs (Next Merge Candidates)

1. **DDC:** `code\rust\wdp\ddc`, `code\rust\wdp\bin\dda_gate.rs`, `code\rust\wdp\bin\ddc_parse.rs`, `src\omega_engine\wdp\ddc`, `src\omega_engine\type\ddc_op.rs`, `src\omega_engine\wdp\bin\omega_coda_cli.rs`
   - 1a. Paper: `atlas\ANA-080-DDC`
2. **Prime Algos:** `code\rust\wdp\prime_algos`, `src\omega_engine\wdp\prime_algos`
   - Paper: `atlas\ANA-081-PRIME-ALGOS`
3. **CODA:** `code\rust\wdp\coda`, `src\omega_engine\wdp\coda`, `src\omega_engine\state`
   - Papers: `atlas\ANA-100-CODA`, `atlas\ANA-101-CODA-A`, `atlas\ANA-102-CODA-Q`, `atlas\ANA-103-CODA-CS-Q`, `atlas\ANA-104-CODA-CS`, `atlas\ANA-105-CODA-OR`, `atlas\ANA-106-CODA-MUR`, `atlas\ANA-107-CODA-FDA`, `atlas\ANA-108-CODA-FOC`, `atlas\ANA-109-CODA-GTLA`, `atlas\ANA-110-CODA-PRIM-AXIOMATICS`
4. **LGGR:** `fm\lean\Math\LGGR`

---

## 4. Verified Duplication & Single-Owner Consolidation Map + Tranches 1–4 Plan

| Pair Compared | Counts (SHA-256) | Inspected Cause of Difference | Consolidation Action |
| --- | --- | --- | --- |
| `fm/lean/Math/OmegaCodex` vs `fm/lean/Aleph/OmegaCodex` | A=4, B=4, **identical=4**, differing=0 | Exact byte-identical copies from Tranche 1 staging. | Review declarations and consumers under §1 (owner: `fm/lean/Aleph/OmegaCodex`). |
| `code/rust/core/ooutwire_primitives` vs `src/omega_engine/wdp/primitives` | A=74, B=64, identical=0, differing=62, onlyA=12, onlyB=2 | Sampled `mark.rs` differs only in `// Origin:` + `// Claim:` URN header lines. | Semantic diff all 62 shared files, select one canonical owner, re-export rather than copy. |
| `code/rust/wdp` vs `src/omega_engine/wdp` (`*genesis*.rs`) | A=25, B=24, identical=0, differing=24, onlyA=1 (`genesis_and_sn.rs`) | Sampled `genesis_refusal.rs` differs only in `// Origin:` header and an appended placeholder `l4_mutation_checks_*` test. | Consolidate into one canonical owner after checking all 24 diffs; reconcile `genesis_and_sn.rs`. |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` vs `fm/lean/Math/WitnessedDifference` | A=12, B=297, identical=0, differing=9, onlyA=3 (`AmplitudeBridge`, `EmpiricalModel`, `PacketAdapter`) | Real content drift (e.g., `ClassicalCorner.lean`: 24,195 B vs 9,625 B; `Composition.lean`: 11,653 B vs 7,711 B). All 12 `ANA-004-WDP` files directly/transitively import `Mathlib`. | Keep Mathlib-dependent modules fenced outside zero-Mathlib `fm/lean/Aleph`. Run `ExportIR.lean` declaration diff before moving zero-Mathlib modules from `fm/lean/Math/WitnessedDifference`. |

### Pre-Existing Build / Config Defects

- **`atlas/ANA-000-ALEPH/lean4/AlephCore/030_HostCommitmentsAndBoundary.lean:495`:** **Repaired** (`congrArg Fin.val h` → `Fin.mk.inj h`); `lake build AlephCore.«030_HostCommitmentsAndBoundary»` exited 0.
- **`atlas/ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean:1952`:** Open (`Unknown identifier Idx3`; `Idx3` is declared at line 612 inside `namespace MinusOne`).
- The `EmbeddedLimitsSource` path and `DecisionMemory` namespace repairs belong to EPIC001 G3.
- EPIC001 G4 owns the stale `code_manipulation` default member. The standalone Aleph IR crate has its own manifest.

### 4.1 Historical tranche inventory

The A1–A5 sequence in §1 supersedes this ordering. These items record leads only. None authorizes deletion or a bulk migration.

1. **Tranche 1** — Review four matching OmegaCodex file pairs under the declaration and caller checks in §1.
2. **Tranche 2A (`WD2` Standalone & Triple-Copied Reasoning Core):** Reconcile `experiments/wd2_standalone/` (11 files) into `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean`, `atlas/ANA-004-WDP/docs/` (resolve missing `wd2_finite_distinction_carriers.md`), and `src/aleph` / `src/omega_engine/wdp`. Use the checked bridge for finite reasoning. Review other owners separately.
3. **Tranche 2B (Lean `Imported`, `WitnessedDifference`, `Math/Reasoning`, & `Derivations/Reasoning`):** Run `fm/lean/AlephIR/ExportIR.lean` + `src/alephir` declaration-level duplicate/axiom census over all remaining uncompiled zero-Mathlib modules in `fm/lean/Math/Imported/` (6 files), `fm/lean/Math/WitnessedDifference/` (297 files), `fm/lean/Math/Reasoning/` (96 files), `fm/lean/Derivations/Reasoning/` (49 files), and `atlas/ANA-000-ALEPH/lean4/AlephCore/` (37 files). Migrate only zero-Mathlib, single-owner modules into `fm/lean/Aleph`, keeping Mathlib-dependent `ANA-004-WDP` files fenced.
4. **Tranche 3 (Rust Single-Owner Consolidation — Primitives, Genesis, and Reasoning):** Reconcile the 62 differing primitive modules, 24 differing `genesis_*.rs` modules (`+ genesis_and_sn.rs`), and 21 active Rust reasoning files (`reasoning_kernel.rs`, `witnessed_reasoning.rs` + distinct `standalone_calculi/witnessed_reasoning.rs`, `witnessed_reasoning_replay.rs`, `cert_reasoning_gates.rs`, `reasoning_density.rs`, `reasoning_gates_stage8.rs`, tests) across `code/rust/` and `src/omega_engine/`. Resolve `src/review/reasoning__mcts.rs` (byte-identical to archive `mcts.rs`). Migrate finite kernel / WD2 / witnessed-reasoning logic onto `src/aleph` (or one shared crate) with zero copied files.
5. **Tranche 4 (Executable Parity Expansion):** Expand the JSONL differential corpus between `src/aleph` (`aleph-check.exe`) and `atlas/ANA-000-ALEPH/lean4` (`aleph-lean-check.exe`) beyond the current 229 cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz up to `n = 64`) as each tranche lands.

### 4.2 `experiments/wd2_standalone` & Rust/Lean Reasoning Fusion Requirements

This section adds `experiments/wd2_standalone` (11 files), all tracked Lean reasoning files (170 in-scope + 2 excluded external false positives), and all tracked Rust reasoning files (40 files) directly into the EPIC000 WDP → Aleph/AlephIR fusion scope.

#### `experiments/wd2_standalone` (11 files)

| File | Bytes | Fusion Target / Status |
|---|---:|---|
| `Census.lean` | 213 | Zero `Mathlib`, zero `Classical.choice`, zero `sorry`/`axiom`; reconcile against `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` |
| `FiniteDistinction.lean` | 4,545 | Zero `Mathlib`, zero `Classical.choice`, zero `sorry`/`axiom`; subset/earlier draft of `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` (35,740 B) |
| `wd2_finite_distinction_carriers.md` | 17,054 | Prose missing from `atlas/ANA-004-WDP/docs/01_substantiated/` (which currently holds `.tex` + companion docs) |
| `wd2_claim_ledger.md`, `wd2_change_log.md`, `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` | 7,480 | Reconcile into `atlas/ANA-004-WDP` claim ledger & change log |
| `witnessed_reasoning_calculus.md`, `witnessed_reasoning_execution.md` | 21,471 | Reconcile with `atlas/ANA-004-WDP/docs/01_substantiated/executable_reasoning_*.md` and `fm/lean/Aleph/1.1.3.0.*` |
| `code/deposit_paths.py`, `code/finite_distinction.py`, `code/tests/test_proved_rows.py` | 14,203 | Reference finite model & tests; mirror key finite WD2 invariants in `src/aleph` / differential fixtures during Tranche 2A |

#### Lean Reasoning Files (170 In-Scope + 2 Excluded External)

| Group | Files | Scan / Diff Evidence | Consolidation Disposition |
|---|---:|---|---|
| `fm/lean/Aleph/{1.1.0.0.20.EngineReasoningGates,1.1.3.0.0.WitnessedReasoning,1.1.3.0.1.ExecutableReasoning,1.1.3.0.2.ReasoningAxioms,1.1.3.0.3.RefinementAxioms}.lean` | 4 (+1 adj.) | Canonical zero-Mathlib owners | Keep as single canonical owner |
| `fm/lean/Math/WitnessedDifference/{WitnessedReasoning,ExecutableReasoning}.lean` | 2 | Distinct namespaces give the theories and certificates different Lean types | Keep both sources until A1–A3 pass and a caller is reviewed in A5 |
| `atlas/ANA-300-TFQM/lean4/{WitnessedReasoning,ExecutableReasoning,ReasoningAxioms,RefinementAxioms}.lean` | 3 (+1 adj.) | Differ from `Aleph/1.1.3.0.*` by 3 lines each (import path / `import Init` position) | Point callers to `fm/lean/Aleph/1.1.3.0.*` (Tranche 2A) |
| `fm/lean/Math/Reasoning/` (top-level + `GradeOne/` + `GradeTwo/`) | 96 | `0` `Mathlib`, `0` `Classical.choice`, `0` `sorry`, `0` `axiom` | Export & deduplicate via `ExportIR.lean` + `aleph-ir`; absorb zero-Mathlib single-owner modules into `fm/lean/Aleph` (Tranche 2B) |
| `fm/lean/Derivations/Reasoning/` (`AgentFour/` + `GradeOne/` + top-level) | 49 | `0` `Mathlib`, `0` `sorry`, `0` `axiom`; 1 `Classical.choice` hit in `FiniteReaders.lean:104` is an axiom-audit check string | Export & deduplicate via `ExportIR.lean` + `aleph-ir`; absorb into `fm/lean/Aleph` (Tranche 2B) |
| `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/lean4/` | 15 | Contains live `EmbeddedLimits.lean` (target for stale `fm/lean/lakefile.toml:989`) | Keep paper-scoped; repoint `EmbeddedLimitsSource` in `fm/lean/lakefile.toml:989` |
| `atlas/ANA-200-SR-GR/lean4/Reasoning/WalkHolonomy.lean` | 1 | Paper-scoped companion (`Reasoning.WalkHolonomy` already indexed in `.olean` run) | Keep paper-scoped; deduplicate against `Aleph` |
| `fm/lean/External/cslib-frontier-main/.../Reasonable.lean` | 2 | Substring false positive (`Reasonable`) | Excluded external dependency |

#### Rust Reasoning Files (40 Tracked `.rs` Files)

| Group | Files | Diff / Role Evidence | Consolidation Disposition |
|---|---:|---|---|
| `code/rust/core/types/reasoning_kernel.rs` ↔ `src/omega_engine/type/reasoning_kernel.rs` | 2 | 2-line diff (`// Origin:` header only) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/wdp/witnessed_reasoning.rs` ↔ `src/omega_engine/wdp/witnessed_reasoning.rs` | 2 | 118-line diff (`// Origin:`/`// Claim:` + placeholder test in `src/omega_engine/wdp/`) | Consolidate onto one owner (Tranche 3) |
| `code/rust/wdp/standalone_calculi/witnessed_reasoning.rs` | 1 | **Distinct module** (31,641 B, 860 lines, 46 pub items; zero common top-level names with root `witnessed_reasoning.rs`, port of `witnessed_reasoning.py`) | Triage into `src/aleph` or dedicated `witnessed_reasoning_calculus` module without overwriting root `witnessed_reasoning.rs` |
| `code/rust/wdp/witnessed_reasoning_replay.rs` ↔ `src/omega_engine/wdp/witnessed_reasoning_replay.rs` (+ 2 `examples/` copies) | 4 | 118-line diff (`// Origin:`/`// Claim:` + placeholder test) | Consolidate onto one owner (Tranche 3) |
| `code/rust/solvers/cert_reasoning_gates.rs` ↔ `src/omega_engine/solver/cert_reasoning_gates.rs` | 2 | 2-line diff (`// Origin:` only across 141 KB!) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/runtime/runtime/quantum/reasoning_density.rs` ↔ `src/omega_engine/engine/quantum/reasoning_density.rs` | 2 | 4-line diff (`engine_types`→`r#type` + `// Origin:`) | Single canonical owner + re-export (Tranche 3) |
| `code/rust/math/information_theory/information/reasoning_gates_stage8.rs` + 7 test files across `code/rust/checks/` and `src/omega_engine/tests/` | 8 | Active tests/gates mirroring reasoning modules | Align imports to single canonical owner (Tranche 3) |
| `src/review/reasoning__mcts.rs` | 1 | SHA `14d927231896`, **byte-identical** to archived `0_omega_engine_archive/.../mcts.rs` | Triage retirement vs archive pointer (Tranche 3) |
| `0_omega_engine_archive/omega_engine_v0.0.2/ascent/engine/reasoning/*` (+ `reasoning_trace.rs`) | 13 | Frozen historical archive | Read-only archive (do not fuse) |
| `atlas/ANA-006-COGOPS/000_relational_reasoning_and_rsi_impossibility/.../*.rs` | 5 | Paper-scoped companion Rust sources | Keep paper-scoped |

---

## 5. Declaration census of 921 compiled shards

The count of explicit axiom declarations covers exported rows only. Use `#print axioms` to identify the dependencies of each theorem.

- **Exporter:** `fm/lean/AlephIR/ExportIR.lean --pairs` (version-matched Lean `4.35.0` and `4.33.0`, proof bodies omitted per default policy).
- **Ingest & analysis engine:** `src/alephir/target/debug/aleph-ir.exe` (`ingest`, `backfill`, `analyze-families`), SQLite `PRAGMA user_version = 4`.
- **Primary 912-shard export (`Aleph`, `WitnessedDifference`, `Imported`, `OmegaCodex`):** `348.66s` across `16` batches (`batch_failures=0`, `receipt_outcomes={'emitted': 912}`, `non_json_stderr=0`).
- **Additional 9-shard reasoning export (`Reasoning`: 5 shards, `WdpReasoning`: 4 shards):** `352` declarations exported (`322` `4.33.0` + `30` `4.35.0`, `1,810` new unique DAG nodes, `0` failures) → **`921` total `.olean` shards indexed**.
- **Database totals (all 921 shards):** `62,994` active declarations, `1,256,785` hash-consed `expr_node` rows, `858` module builds, `missing_sig_decls = 0`, `index_coverage_complete = true`.
- **`aleph-ir analyze-families` (pre-reasoning 912-shard run, `--limit 200`):** outcome `accepted`, `200` clusters returned (limit cap) in each of `exact_expression_clusters`, `shared_body_clusters`, `exact_type_clusters`, `stripped_type_clusters`, and `coercion_stripped_clusters`.

### 5.1 Compiled `.olean` Coverage vs On-Disk `.lean` Sources

| Root | On-Disk `.lean` | Exported `.olean` | Toolchain Split | Ingested Modules | Active Declarations | Kind Breakdown |
|---|---:|---:|---|---:|---:|---|
| `Aleph` | 1,177 | 848 | `4.35.0:147, 4.33.0:701` | 796 | 57,943 | def:28071, theorem:23376, ctor:3305, recursor:1596, inductive:1595 |
| `WitnessedDifference` | 297 | 58 | `4.33.0:36, 4.35.0:22` | 51 | 4,128 | def:1911, theorem:1902, ctor:153, inductive:81, recursor:81 |
| `Imported` | 6 | 2 | `4.33.0:1, 4.35.0:1` | 2 | 208 | def:100, theorem:90, inductive:6, ctor:6, recursor:6 |
| `OmegaCodex` | 4 | 4 | `4.33.0:4` | 4 | 363 | theorem:200, def:145, inductive:6, ctor:6, recursor:6 |
| `Reasoning` | 96 | 5 | `4.33.0:4, 4.35.0:1` | 3 | 121 | def:68, theorem:41, ctor:6, inductive:3, recursor:3 |
| `WdpReasoning` | 4 | 4 | `4.33.0:4` | 2 | 231 | def:118, theorem:68, ctor:19, inductive:13, recursor:13 |

> Coverage note: `.olean` shards cover the pre-built subset of `fm/lean` plus newly built `AnomalonCosmosMathWDCore` and `LpCochains`. Uncompiled `.lean` files on disk are **not** included in this declaration-level census.

### 5.2 Cross-Root Duplicate & Collision Summary (Auto-Generated Boilerplate Excluded)

| Check | Total Clusters / Collisions | `Aleph` ∩ `WD` | `Aleph` ∩ `WdpReasoning` | `Aleph` ∩ `Reasoning` | `Aleph` ∩ `OmegaCodex` | `Aleph` ∩ `Imported` | `WD` ∩ `Imported` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact `type_key` (size ≤ 100) | 612 | 458 | 132 | 10 | 18 | 6 | 2 |
| Exact `exact_key` (with body, size ≤ 100) | 245 | 170 | 67 | 5 | 6 | 2 | 0 |
| Structural `skeleton_key` (size ≤ 50) | 593 | 443 | 132 | 6 | 15 | 6 | 2 |

- **Full-name multi-module collisions:** `1,400` total (`543` cross-root).
- **Cross-root leaf-name collisions with `Aleph` (len ≥ 6, non-generic):** `572`.
- **Within-corpus theorem `type_key` clusters (non-boilerplate):** `905` clusters covering `1,965` theorem declarations.
- **Within-corpus exact body clusters (`exact_key`):** `944` clusters covering `2,734` declarations.
- **Explicit `axiom` declarations (`kind = 'axiom'`):** `0`.

### 5.3 Sample Cross-Root Exact `type_key` Matches (First 12)

| Key | Size | Roots | Sample Members |
|---|---:|---|---|
| `0e5dc9a97dad73f4` | 24 | `Aleph,Imported,WitnessedDifference` | `Aleph.0.0.0.0.2.Reports::Aleph.Report.Admission (def)`; `Aleph.0.0.0.0.2.Reports::Aleph.Report.Demand (def)`; `Aleph.0.0.0.0.2.Reports::Aleph.Report.Report (def)`; `Aleph.0.0.0.0.6.TeachingInterface::Aleph.Teaching.Comparison (def)` |
| `778e803d7531a298` | 59 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.PtdRel (inductive)`; `Aleph.0.0.2.3.1.PrimitiveCore::PrimitiveCore.Setting (inductive)`; `Aleph.0.0.2.5.0.UnnamedStructure::Unnamed.Unpointed (inductive)`; `Aleph.0.0.2.5.6.Yardstick::UnnamedStructure.C1.PointedBill (def)` |
| `11c99ed6ef32cbb2` | 43 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.1.Relation::Aleph.Relation.directed (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.D2 (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.S2 (def)`; `Aleph.0.0.1.1.0.BooleanDifference::Aleph.BooleanDifference.S2 (def)` |
| `09a03d7544a1e37c` | 42 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.BitTok (inductive)`; `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.Port (inductive)`; `Aleph.0.0.0.0.1.Relation::Aleph.Relation.On (def)`; `Aleph.0.0.0.0.1.Relation::Aleph.Relation.Witnessed (inductive)` |
| `e10666d98476c333` | 32 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.2.0.Apartness::Aleph.Apartness.IsApart (inductive)`; `Aleph.0.0.2.0.0.PointedInitiality::Aleph.PointedRelations.Irrefl (def)`; `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.Cotrans (def)`; `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.Located (def)` |
| `1d0b16a55d42f962` | 30 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.1.0.BooleanDifference::Aleph.BooleanDifference.counterpart (def)`; `Aleph.0.0.2.1.0.PrimitiveDifference::OmegaCodex.PrimitiveDifference.counterpart (def)`; `Aleph.0.2.4.0.0.CapabilityAdequacy::CognitiveWarfare.CapabilityAdequacy.transferCapability (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.registerReset (def)` |
| `a3efa466cb8a90dc` | 11 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.d2 (def)`; `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.s2 (def)`; `Aleph.0.0.2.0.0.PointedInitiality::Aleph.PointedRelations.loop (def)`; `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.oneOcc (def)` |
| `f18bc8352f7e7a84` | 11 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.TwoPointCarrier (def)`; `Aleph.0.1.2.0.0.TwoPointIndexObstruction::Aleph.TwoPointIndexObstruction.NatIndexed (def)`; `Aleph.0.1.5.0.0.ReportCapacity::Aleph.ReportCapacity.HaltsAtMostOne (def)`; `Aleph.1.1.0.0.29.FirstThings::WitnessedDifference.FirstThings.TwoPointCarrier (def)` |
| `db577496fb4109a1` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.Mark::Aleph.EmptyCarrier.no_report_in_empty_expr.match_1_1 (def)`; `Aleph.0.0.0.0.0.PreMark::Aleph.PreMark.no_empty_reader.match_1_1 (def)`; `Aleph.0.2.1.3.0.FiniteReportWidth::Anomalon.Observations.empty_observations_control.match_1_1 (def)`; `Aleph.1.2.0.0.18.EdgeWithoutNodes::WitnessedDifference.EdgeWithoutNodes.no_empty_filling.match_1_1 (def)` |
| `4b7a4e160f8b3425` | 5 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.coupledQ1 (def)`; `Aleph.0.0.0.0.0.MinusOne::Aleph.MinusOne.coupledQ2 (def)`; `Aleph.1.1.0.0.201.LggrVIII::LggrVIII.openChainD1 (def)`; `Aleph.LggrVIII::LggrVIII.openChainD1 (def)` |
| `3aef74125a7f9943` | 4 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.loopStep (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.emptyRelation (def)`; `Aleph.0.2.5.0.8.FourStartingPoints::Eschaton.Controls.singletonActive (def)`; `WitnessedDifference.Beginning::WitnessedDifference.Beginning.loopStep (def)` |
| `258c002161bf3228` | 2 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport::WitnessedDifference.Beginning.not_forced_of_model (theorem)`; `WitnessedDifference.Beginning::WitnessedDifference.Beginning.not_forced_of_model (theorem)` |

### 5.4 Sample Cross-Root Exact Body Matches (`exact_key`, First 12)

| Key | Size | Roots | Sample Members |
|---|---:|---|---|
| `b73969e05ece1085` | 77 | `Aleph,OmegaCodex,Reasoning,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.ofNat.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.allSlotLists4.match_1 (def)`; `Aleph.0.1.5.1.0.GeneratedTallyLaws::Aleph.GeneratedCounting.natToTally.match_1 (def)`; `Aleph.0.1.5.5.0.LiftSchedules::Aleph.LiftSchedules.pow2.match_1 (def)` |
| `bd253d75a4863b79` | 87 | `Aleph,OmegaCodex,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.toNat_ofNat.match_1_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.pow_pos_of_pos4.match_1_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.pow_succ_gap4.match_1_1 (def)`; `Aleph.0.1.5.5.0.LiftSchedules::Aleph.LiftSchedules.S_ge_id.match_1_1 (def)` |
| `c01bce6bf92f125a` | 22 | `Aleph,OmegaCodex,WitnessedDifference` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.card.match_1 (def)`; `Aleph.0.1.6.0.0.Paper000Relational::Paper000Relational.runWord.match_1 (def)`; `Aleph.0.2.1.3.1.FiberWidth::Aleph.Discovery.FiberWidth.idxOf.match_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList.match_1 (def)` |
| `d96f5acc375ce2aa` | 30 | `Aleph,WitnessedDifference` | `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.pick.match_1 (def)`; `Aleph.0.2.4.2.0.GuardedQuery::GuardedQuery.planGo.match_3 (def)`; `Aleph.0.2.4.4.0.ReportFibers::ReportFibers.applyWord.match_1 (def)`; `Aleph.0.3.5.0.0.Paper001Contextual::Paper001Contextual.firstIsZero.match_1 (def)` |
| `434448fad1e68aba` | 24 | `Aleph,WitnessedDifference` | `Aleph.0.0.2.1.2.ApartnessSchemaPrices::WitnessedDifference.ApartnessSchemaPrices.pairView.match_1 (def)`; `Aleph.0.0.2.5.5.ReflectionBridges::Unnamed.Reflective.witnessedVerdict.match_1 (def)`; `Aleph.0.1.3.2.0.ContextualRepair::Aleph.ContextualRepair.pairIndex.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.boolToNat4.match_1 (def)` |
| `677a916a7c58a2c8` | 21 | `Aleph,OmegaCodex` | `Aleph.0.1.1.1.0.TallyArithmetic::Aleph.Arithmetic.Tally.toNat_card.match_1_1 (def)`; `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.length_filter_split.match_1_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList_length_le.match_1_1 (def)`; `Aleph.0.2.3.1.2.ObservationalAdequacy::Aleph.Discovery.ObservationalAdequacy.dedupList_nodup.match_1_1 (def)` |
| `c5ab598ad8193f00` | 17 | `Aleph,WdpReasoning` | `Aleph.0.0.2.3.3.DerivationBasic::Derivation.slotOk.match_1 (def)`; `Aleph.0.1.4.0.0.SeparationProgress::OmegaCodex.MinimalSeparation.slotOk4.match_1 (def)`; `Aleph.0.2.3.1.6.Diagnostics::Aleph.Discovery.Pfp.selectLeast.match_1 (def)`; `Aleph.0.2.4.2.0.GuardedQuery::GuardedQuery.planGo.match_1 (def)` |
| `47011bd475ab9da1` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.1.5.1.0.GeneratedTallyLaws::Aleph.GeneratedCounting.partialStepFin3.match_1 (def)`; `Aleph.0.4.0.0.0.CyclePeriod::Aleph.CyclePeriod.tgt.match_1 (def)`; `Aleph.0.4.1.0.0.IntegerCochains::Aleph.CyclePeriod.threeValues.match_1 (def)`; `Aleph.0.4.1.7.0.GraphAutomorphisms::Aleph.GraphAutomorphisms.flipV.match_1 (def)` |
| `d0d86c3d7fe20689` | 9 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.0.Mark::Aleph.EmptyCarrier.no_report_in_empty_expr.match_1_1 (def)`; `Aleph.0.0.0.0.0.PreMark::Aleph.PreMark.no_empty_reader.match_1_1 (def)`; `Aleph.0.2.1.3.0.FiniteReportWidth::Anomalon.Observations.empty_observations_control.match_1_1 (def)`; `Aleph.1.2.0.0.18.EdgeWithoutNodes::WitnessedDifference.EdgeWithoutNodes.no_empty_filling.match_1_1 (def)` |
| `43d09501136dc91e` | 7 | `Aleph,WitnessedDifference` | `Aleph.0.2.2.0.0.ObserverResolution::Reasoning.ObserverResolution.memB.match_1 (def)`; `Aleph.0.2.4.4.0.ReportFibers::ReportFibers.evalWindows.go.match_1 (def)`; `Aleph.0.2.5.0.1.ColumnInstallation::OmegaCodex.Genesis.GenesisRealization.columnEvents.match_1 (def)`; `Aleph.0.4.2.3.0.SignedCutProducts::Aleph.SignedCutProducts.joinEdges.match_1 (def)` |
| `640676a6e31b0846` | 6 | `Aleph,WitnessedDifference` | `Aleph.0.0.1.0.0.PointedRelations::Aleph.PointedRelations.TwoPointCarrier (def)`; `Aleph.1.1.0.0.29.FirstThings::WitnessedDifference.FirstThings.TwoPointCarrier (def)`; `Aleph.ANA000.000.PreGen::Aleph.ANA000.«000.PreGen».TwoPointCarrier (def)`; `Aleph.ANA000.PreGenesis::Aleph.ANA000.PreGenesis.TwoPointCarrier (def)` |
| `8b73c90b0f5a3246` | 6 | `Aleph,WitnessedDifference` | `Aleph.0.0.0.0.6.TeachingInterface::Aleph.Teaching.Sameness (def)`; `Aleph.0.0.2.1.4.RelationLabels::Anomalon.Ground.ZeroRelation (def)`; `Aleph.0.0.2.2.0.DifferenceVocabulary::OmegaCodex.Cosmos.PrimitiveVocabulary.ZeroRelation (def)`; `Aleph.0.0.2.5.6.Yardstick::UnnamedStructure.C1.Bill (def)` |

### 5.5 Sample Full-Name Multi-Module Collisions (First 15)

| Constant Name | Roots | Modules |
|---|---|---|
| `WitnessedDifference.Beginning.Forced` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.GlueKer` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.HasSecondEdge` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.HasThird` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.IsEnd` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.Supported` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.beginningBill` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.beginning_embeds` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.bill_leaves_open` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.collapse` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.collapse_not_rehousing` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.isEnd_iff_glue` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.loopStep` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.loop_step_not_oneway` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |
| `WitnessedDifference.Beginning.merge_makes_loop` | `Aleph,WitnessedDifference` | `Aleph.0.0.2.0.1.OccurrenceSupport`, `WitnessedDifference.Beginning` |

### 5.7 LFIR Schema Mapping (`R0–R5` / `F01–F14`), Stage A+B Census, & Coverage Denominators

Integrated from the historical references [lfir_rf_mapping.md](https://github.com/dbccpage/omega_codex/blob/a4bf3c2e781c0f84b1f01f70352121069f2bed5d/omega_engine/alephir/documentation/lfir_rf_mapping.md) and [lfir_stage_ab_inventory.md](https://github.com/dbccpage/omega_codex/blob/a4bf3c2e781c0f84b1f01f70352121069f2bed5d/omega_engine/alephir/documentation/lfir_stage_ab_inventory.md) (inventory pins `6fa8c1ce` / base `508e3cfb`, `AuthorityEffect: None`, Lean `v4.35.0`). No second IR or competing Aleph enumeration is introduced.

#### Reconstruction Levels `R0–R5`

| Level | Meaning | Existing Surface | Verdict |
|---|---|---|---|
| `R0` Indexed | Source declaration identified | `ir.py` `DeclRecord`/`Interner`; `inventory.py`; Rust `inventory.rs` + `store.rs` | Covered (no new machinery) |
| `R1` Classified | Assigned canonical Aleph path(s) | Rust `inventory.rs` vs `_aleph_tree` (`aleph_address_tree_v1`); `index.py` | Covered (`R1 ≠ R2`: assignment is not decomposition) |
| `R2` Structurally decomposed | Decomposed into declared Aleph constructions | `detect.py`, `generalize.py`, `conditions.py`, `transport_ir.py` | Partial (add record field in Stage C) |
| `R3` Definitionally reconstructed | Definitional equivalence under a specified Lean environment | `reconstruction.py`; Lean `ReconstructIR` / `KernelCongruence` | Covered as procedure (failed `rfl`/replay does not establish inequivalence) |
| `R4` Mathematically reconstructed | Independent mathematical equivalence established | `verify.py` + `evaluate.py` `evidence_status` ladder | Partial (bind `R4` to named evidence level in Stage C) |
| `R5` Foundation-relative reconstruction | Justified from declared Aleph primitive basis, external assumptions disclosed | Adjacent only (`distinction_contract.py`, `DemandCheck`) | New record field, not a new system (Stage E/F; `R3`/`R4` do not imply `R5`) |

#### Failure Classes `F01–F14` & Closure-Ledger Status Alignment

Existing Rust failure surface: `MathematicalOutcome::{Obstructed, Refused, Unresolved, BudgetExhausted}` (`src/alephir/src/outcome.rs`).

| Codes | Status | Mapping Notes |
|---|---|---|
| `F01`–`F05`, `F08`, `F12`, `F13` | Covered | Parse/elaboration/deps/unsupported/unclassified/digest-mismatch/`BudgetExhausted`/`Unresolved` |
| `F06`, `F07`, `F09`, `F11`, `F14` | Partial | Missing decomposition/reconstruction rule (currently absence), missing assumption (demand-side covered by `DemandCheck`), ambiguity (`transport_ir.py` / `ObstructionResult.by_class`), unaccounted host commitment (per-claim Stage §14 work) |
| `F10` (Candidate missing primitive) | New, gated | **Binding fence:** `F04`, `F06`, and `F07` do **not** establish `F10`. `F10` may only be recorded after Stage I/J structural search, equivalence tests, and reconstruction attempts leave a residue. |

Closure-ledger vocabulary (reusing `distinction_contract.py` `STATUSES`): already present are `PROVED`, `FINITELY CHECKED`, `CONJECTURED`, `REFUTED`. Charter additions: `VERIFIED` (bound to `evidence_status` ≥ toolchain-compatible with a checker receipt), `ASSUMED`, `UNDERDETERMINED` (distinct from `OPEN`: `OPEN` is a work state, `UNDERDETERMINED` is a conclusion about the demand), and `IMPLEMENTATION BLOCKED` / `RECONSTRUCTION BLOCKED` / `RESOURCE BLOCKED` (ledger states mapped to F-class / `BudgetExhausted`).

#### Stage A+B Enumeration Census, `AlephIR` Repair, & Phase 2 `Finset` Fence

- **`_aleph_tree` parity (`6fa8c1ce`):** `fm/lean/Aleph/_aleph_tree.json` and `_aleph_tree.yaml` agree with each other and with `git ls-tree` (`1,203` total files, `1,177` `.lean`, `826` address files, `809` address nodes, `16` shared addresses, `351` non-address modules, `62` sciences annex, `102` sciences external). Earlier Dec 25 drift (`797` vs `896`) is superseded. Authoritative generator: `fm/lean/Aleph/build_aleph_tree.py`.
- **Lean `AlephIR` repair:** stale `FiniteLiftObstruction` and `MarkedPartition` roots removed (absorbed into `fm/lean/Aleph/0.8.1.0.{9,10}.*.lean`); orphan `SubstDemand` registered. Post-repair build: `lake build AlephIR aleph-demand-check` exited `0` (9 jobs, Lean `v4.35.0`).
- **LLR successor:** `fm/aleph_llr/` is absent; surviving code lives in `omega_engine/alephir/llr/` (renamed from `omega_engine_one_aleph_ir/`) and `aleph_ir/llr.py`.
- **Phase 2 `AlephExternal/` `Finset` fence:** `201` `.lean` files in `fm/lean/Aleph/AlephExternal/` (`82` in `0.4.4.0.*`/`0.4.5.0.*`, `50` using `Finset`, keystone `0.4.4.0.48.Finite.lean`, `96` distinct `Finset.*` grep hits). `Finset` is absent from Lean core `v4.35.0`; this remains a separate core-only `FSet` port commission (`F04`/`F06` residue, never `F10`).
- **Stage C–N coverage denominators (pin `6fa8c1ce` / base `508e3cfb`):** `files(repo, P) = 228,654` tracked `.lean` files (`fm/lean/Math`: `190,783`, `fm/lean/External`: `28,059`, `fm/lean/Aleph`: `1,177`, `fm/lean/Sciences`: `166`, `fm/lean/AlephIR`: `18`). `decls(X, P)` keeps elaboration failures inside the denominator as `F02`/`F03` (never excluded).
- **Stage C residuals:** (1) add `R`-level and `F`-code fields to existing `ir.py`/`store.rs` record (`R2`/`R4`/`R5`, `F06`/`F07`/`F09`/`F11`/`F14`); (2) full-tree rerun of the 524 Python tests under `omega_engine/alephir/` (sparse-checkout Stage A+B run: `471` passed / `8F` / `29E` / `16` skipped); (3) full `fm/lean` lake build + `build_aleph_dag.py --check` / `check_import_boundary.py`; (4) separate Phase 2 `FSet` port commission; (5) Stage H Mathlib pin and ingestion.

---

## 6. Lean and Rust agreement on 229 cases (FINITELY CHECKED)

These historical comparisons cover only the enumerated inputs. They are separate from the Lean-to-Lean certificate agreement in §1.

- **Lean 4 binary:** `atlas/ANA-000-ALEPH/lean4/.lake/build/bin/aleph-lean-check.exe` (Lean `v4.35.0`, built from `AlephCore/AlephCheckMain.lean`, zero `sorry`/`axiom`/`Mathlib`).
- **Rust binary:** `src/aleph/target/debug/aleph-check.exe` (`src/aleph/Cargo.toml`, standalone crate matching `src/alephir/Cargo.toml`).
- **Differential suite result:** 5/5 tests passed in 0.18s (`unit_core_invariants`, `lean_and_rust_binaries_match_fixture_corpus` [54/54], `differential_detects_perturbed_verdict`, `lean_and_rust_match_seeded_random_cases` [50/50], `lean_and_rust_match_large_carrier_fuzz` [125/125, max `n=64`, Rust `66ms`, Lean `99ms`]; total `229/229` differential cases matched).
- **Large-carrier fuzz coverage (`lean_and_rust_match_large_carrier_fuzz`, seed `0xA1EF_F022_C0DE_0064`, 125 cases):**
  - `words_norm`: 20 cases, word lengths `24..=64`
  - `obstruction_check`: 20 cases, `n ∈ 16..=64` (includes 3 explicit fiber-constant large carriers at `n = 32, 48, 64`)
  - `fin_decode`: 20 cases, `n ∈ 16..=64` (start, middle, end, duplicate, and absent queries)
  - `refinement_joint`: 15 cases, `n ∈ 16..=48`
  - `auth_check`: 15 cases, `n ∈ 16..=48` (with and without `authorize_map`)
  - `minus_one_check`: 15 cases, `num_toks ∈ 10..=32`, `glue ∈ 0..=48` edges (multi-hop `LocusEq` chains, role-preserving & cross-role, coherent & incoherent)
  - `relation_wir`: 10 cases, square matrices `n ∈ 12..=32`
  - `cycle_certify_gluing`: 5 cases, signed ints in `[-100_000, 100_000]` (exact coboundaries and non-exact cochains)
  - `finite_models_control`: 5 cases, `u64` coords up to `10_000_000`, `mem_values` length `24..=48`, `history` length `20..=40`
  - Negative controls: perturbed verdicts rejected on both the 54-case fixture corpus and the 125-case large-carrier fuzz stream.
- **`src/alephir` regression baseline:** `cargo test --manifest-path src/alephir/Cargo.toml` (`39 passed; 0 failed; 0 ignored`).

---

## 7. 9-Directory Review Synthesis (772 / 772 Files)

| Directory | Files | `CANONICAL_OWNER` | `DUPLICATE_CANDIDATE` | `MATHLIB_FENCED` | `HISTORICAL_FROZEN` | `GAP_TO_CLOSE` | `SUPPORTING_ASSET` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `atlas/ANA-000-ALEPH/levels` | 209 | 0 | 12 | 0 | 0 | 0 | 197 |
| `atlas/ANA-000-ALEPH/images` | 88 | 0 | 0 | 0 | 0 | 0 | 88 |
| `atlas/ANA-000-ALEPH/docs` | 151 | 0 | 2 | 0 | 0 | 0 | 149 |
| `atlas/ANA-000-ALEPH/archive_historical` | 4 | 0 | 0 | 0 | 4 | 0 | 0 |
| `atlas/ANA-000-ALEPH/code` | 92 | 14 | 0 | 0 | 0 | 0 | 78 |
| `atlas/ANA-004-WDP/docs` | 86 | 1 | 0 | 0 | 0 | 0 | 85 |
| `atlas/ANA-004-WDP/lean4/WitnessedDifference` | 12 | 0 | 1 | 11 | 0 | 0 | 0 |
| `atlas/ANA-000-ALEPH/lean4/AlephCore` | 37 | 29 | 5 | 0 | 0 | 3 | 0 |
| `atlas/documentation` | 93 | 4 | 2 | 0 | 4 | 0 | 83 |
| **Total** | **772** | **48** | **22** | **11** | **8** | **3** | **680** |

*Note:* `atlas/ANA-000-ALEPH/lean4/AlephCore` had 36 pre-existing files plus `AlephCheckMain.lean` added for the Lean↔Rust differential binary (`37` total).

Term counts observed across the 9 directories (file-level match counts):

- `One`: 131 | `WDP`: 109 | `PrimDiff` (`primitive difference`): 60 | `Terms` (`Terms`/`holds_on`/`supplies_terms`): 59
- `AlephIR`: 51 | `GenOngoing` (`genesis ongoing`): 40 | `U0`: 16 | `U1`: 11 | `Alpha` (`alpha_engine`/`alpha_kernel`): 6 | `WIR`: 5

### 7.1 `atlas/ANA-004-WDP/lean4/WitnessedDifference` (12 files) — Mathlib Fence Confirmed

Direct inspection and import scanning confirm that **all 12 files are transitively Mathlib-dependent** and must remain fenced outside the zero-Mathlib `fm/lean/Aleph` core:

- **11 files directly `import Mathlib`** (or `Mathlib.*`): `AmplitudeBridge.lean`, `ClassicalCorner.lean`, `ClassicalPackage.lean`, `Composition.lean`, `DyadicCompactOpen.lean`, `EmpiricalModel.lean` (also uses `Classical.choice`), `InstrumentAdapter.lean`, `PresentationCompletion.lean`, `PresentationDuality.lean`, `ProtectedCharacterQuotient.lean`, `ToleranceAdapter.lean` (also uses `Classical.choice`).
- **1 file transitively imports Mathlib:** `PacketAdapter.lean` imports `WitnessedDifference.EmpiricalModel` alongside `Aleph.«1.1.0.0.117.Measurement»` (its header explicitly notes rational/empty-set notation collision between Mathlib and core modules).
- **Zero proof `sorry`/`admit`/`axiom` declarations:** A targeted declaration-line check (`^\s*axiom |^\s*sorry\b|^\s*admit\b`) returned 0 hits across both `AlephCore/` and `atlas/ANA-004-WDP/lean4/WitnessedDifference/`. (Earlier raw-text flags on `ClassicalCorner.lean`, `AlephCheckMain.lean`, and others came from prose/comments or the string literal `"admit"` in JSON parsing.)

### 7.2 `atlas/ANA-000-ALEPH/lean4/AlephCore` (37 files)

- **Repaired build defect:** `030_HostCommitmentsAndBoundary.lean` line 495 (`congrArg Fin.val h` → `Fin.mk.inj h`) now compiles cleanly via `lake build AlephCore.«030_HostCommitmentsAndBoundary»`.
- **Remaining recorded gaps (`GAP_TO_CLOSE`):**
  - `4.0.ConstructiveSynthesis.lean` line 1952: `Unknown identifier Idx3` — `Idx3` is defined at line 612 inside `namespace MinusOne` (closed line 702), while `namespace LiftForgetAndCohomology` (line 1641) opens `MinusOne`; verify namespace shadowing/disambiguation before editing.
  - `5.4.SnSyntaxDescent.lean`: conservatively retained (12 unmapped declarations noted in prior audit).
- **Stem overlaps (`DUPLICATE_CANDIDATE`, verify parity before retiring):** `1.0.Core.lean`, `2.2.Transport.lean`, `3.3.IrLedgerCore.lean` (26-byte forwarding import to `Aleph.IrLedgerCore`), `3.4.IrLedgerCounterexamples.lean` (37-byte forwarding import to `Aleph.IrLedgerCounterexamples`), `9.0.PhysicsAscent.lean` (27-byte forwarding import to `Aleph.PhysicsAscent`).
- **New Lean executable added:** `AlephCheckMain.lean` builds cleanly to `.lake/build/bin/aleph-lean-check.exe` using `AlephCore.«1.0.Core»` and `Lean.Data.Json`.

### 7.3 Exact SHA-256 Duplicate Groups Across the 9 Directories (6 groups)

1. Six identical empty/stub `__init__.py` files under `atlas/ANA-000-ALEPH/levels/mssn/{ansi_sql,computation,cosmology_astrophysics,llms,mathematics,physics}/code/__init__.py`.
2. `atlas/ANA-000-ALEPH/levels/mssn/ansi_sql/databases/README.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/databases/README.md`.
3. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/hypothesis_ledger.md` == `atlas/ANA-000-ALEPH/levels/mssn/physics/hypothesis_ledger.md`.
4. `atlas/ANA-000-ALEPH/levels/mssn/cosmology_astrophysics/lean4/CosmologyAstrophysicsCore.lean` == `.../CosmologyCore.lean`.
5. `atlas/ANA-000-ALEPH/docs/followup_import_audit.txt` == `atlas/ANA-000-ALEPH/docs/import_audit.txt`.
6. `atlas/documentation/long_horizon_v4_pilot/m2a_m3/canonical_hashes_out_a.json` == `.../canonical_hashes_out_b.json` (expected paired-run hash receipt — keep both).

### 7.4 `atlas/ANA-000-ALEPH/images` (88 files)

- **66 of 88 SVGs** under `images/{gen,mssn,sn}/` (22 each) had no matching filename reference in `.md`/`.tex`/`.json`/`.yaml`/`.py`/`.html`/`.toml` files scanned across `ANA-000-ALEPH`, `ANA-004-WDP`, and `atlas/documentation`. Keep them in place pending a reader-tab or external-link check before any archival decision.

### 7.5 `atlas/ANA-004-WDP/docs` (86 files)

- `WDP_DERIVATION_DAG.md` reports 68 core WDP/WD2 nodes (50 `PROVED_LEAN`, 18 `DEFINITION`, 0 `PROVED_PROSE`, 0 `OPEN`) and 151 nodes with upstream prerequisites (114 `PROVED_LEAN`, 33 `DEFINITION`, 2 `ADMITTED_PRIMITIVE`, 2 `SOURCE_RECORD`). This is the prose DAG summary; it links to `dag/derivation_dag.json` and does not itself re-run Lean builds.

### 7.6 `atlas/ANA-000-ALEPH/code` (92 files) & `archive_historical` (4 files)

- `aleph_finite_models.py` supplies the finite controls (`near`/`separated`, `memory_report`, `HistoryEvent`, EK `table_count`) mirrored in `src/aleph/src/finite_models.rs`.
- `archive_historical` (4 files) remains frozen and read-only (`HISTORICAL_FROZEN`).

### 7.7 `atlas/documentation` (93 files)

- Active canonical records: `anomalon_cosmos/canonical_aleph_alignment.md`, `math_aleph_merge/CENSUS_AND_RECEIPT.md`, `math_aleph_merge/DELETION_LEDGER.md`, and this ledger.
- Note that `canonical_aleph_alignment.md` records `ANA-000`–`ANA-003` alignment and CODA boundaries explicitly: no second cosmos beside `fm/lean/Aleph`, and `O` is symmetric while arbitrary WIR is not.

---

## 8. Claim Hygiene Summary

1. **What EPIC000 supports:** Verified on-disk inventory for all 10 fusion terms across 12 canonical roots plus `experiments/wd2_standalone` (11 files), tracked Lean reasoning files (170 in-scope + 2 external), and tracked Rust reasoning files (40 files); complete 772/772 file accounting across the 9 requested directories; integrated LFIR Stage A+B schema mapping (`R0–R5` / `F01–F14`), `_aleph_tree` parity census (`6fa8c1ce`/`508e3cfb`), `AlephExternal/` `Finset` fence, and coverage denominators linked from `omega_engine/alephir/documentation/`; live `ExportIR.lean` + `aleph-ir` declaration-level deduplication census over 921 compiled `.olean` shards (`62,994` active declarations, `0` explicit `axiom` declarations); clean compilation of `AlephCore.«030_HostCommitmentsAndBoundary»` and `aleph-lean-check.exe` under Lean `v4.35.0`; and identical canonical JSON verdicts between the Lean 4 and Rust binaries on 229 differential cases (54 fixtures + 50 baseline random + 125 large-carrier fuzz cases up to `n = 64`), with passing mutation negative controls.
2. **What EPIC000 does not support:** It does not establish formal semantic equivalence between arbitrary Rust code and Lean propositions, does not cover uncompiled `.lean` files outside the 921 exported `.olean` shards (including most of `Math/Reasoning/` and `Derivations/Reasoning/`), does not replace the owed full-tree rerun of the 524 Python tests under `omega_engine/alephir/` (Stage A+B ran in a sparse checkout), does not absorb the 12 Mathlib-dependent `ANA-004-WDP` Lean files or the 201 `AlephExternal/` files, and does not delete or merge duplicate files on disk.
3. **Narrowest defensible claim:** Under the local Lean (`v4.33.0`/`v4.35.0`) and Rust toolchains, all 772 files in the 9 target directories plus `experiments/wd2_standalone` and Rust/Lean reasoning files are inventoried, LFIR `R0–R5`/`F01–F14` boundaries and Stage C–N denominators are attached from the historical references, the 921 compiled `.olean` shards are indexed in `aleph-ir` for Tranche 1–2B deduplication triage, and the Lean and Rust `src/aleph` binaries agree on all 229 tested finite cases.
4. **Next test needed** — Implement A1 and check both verdicts, including the six mutations, before claiming a working integration.
