# AlephIR training and batch review template

**Status:** Canonical v1 for AlephIR batch review. **AuthorityEffect:** None.

Train the model to decide **whether to reuse a declaration, preserve a distinct proof, or defer**, and to give the reviewer the evidence and exact next action. A training example includes real Lean statements, source spans, the terms for the proposed change, observed checks, and a checked decision. Declaration names alone carry too little information for this task.

## What Batch 001 actually learned

Claude applied five proof replacements and acted on specific failures. The Unicode name validator was too narrow, a malformed candidate could stop its neighbors from being checked, and the engine and verifier exceeded the memory cap when run together. The repaired run handled those cases differently. Its second run reproduced the candidate classifications and module outcomes. That is evidence of a changed process and repeatability. The PR has no held-out measurement of a learned policy, no completed training export, and no record of model training.

AlephIR already supported acquisition, family-aware filtering, and dataset export. Batch 001 archived a report listing 200 of 1,146 clusters and standalone replay rows with engine request binding unavailable. The acquisition command explicitly refuses a partial cluster list and expects the corresponding export evidence. The archived results contain 37 kernel-definitional, 7 exact-structural and 162 unresolved pairs. They are useful for review and for designing fixtures. The examples here retain their unbound provenance and stay out of training and scoring.

[Batch 001 repair receipt](https://github.com/dbccpage/omega_codex/blob/98bdcff2dfb60feee1f19d8123b7212e8b6c5ee9/omega_engine/alephir/experiments/campaign_batch_001/REPAIR_RECEIPT.md) · [Existing acquisition and dataset contract](https://github.com/dbccpage/omega_codex/blob/98bdcff2dfb60feee1f19d8123b7212e8b6c5ee9/omega_engine/alephir/docs/ACQUISITION_AND_DATASET.md)

## Instructions for the agent running a batch

Use **100 seed modules** as the batch unit. Count the dependency closure, declarations, candidate pairs, and applied edits separately. Batch 001 illustrates why: 75 seeds became a 102-module closure, 100 modules built, and 206 pairs reached Lean. Run `select_batch.py <batch-id>` from the campaign directory. The selector defaults to 100 seeds as of Batch 002.

1. **Freeze the run.** Record the clean Git revision, inventory and seed manifest digests, exact toolchain and tool hashes, memory cap, per-stage timeouts, candidate selection rule, ordering, review budget, and the SHA-256 commitment to a private, randomly generated split seed. Keep the seed and holdout membership in access-controlled storage. Select 100 eligible seeds and save rejected seeds with reasons. If fewer qualify, report a partial batch. After freezing, report failures against the original denominator. For a holdout, freeze the family groups and score rubric before exposing results to the agent.
2. **Build, export, and preserve.** Record one status per closure module with a diagnostic or receipt for every failure. Distinguish a kernel OOM, timeout, compile error, and dependency block. Save the complete cluster list and the export shards needed by the declared acquisition input. If the run retains only a subset, record its coverage and keep its rows in review. Save all output in a fresh directory.
3. **Replay candidates and controls.** Keep every selected request and its outcome, including missing, invalid and uncheckable rows. Give each case a stable ID from its pinned revision, declaration identities and intended relation. Keep the per-attempt request ID for tracing reruns. Save the exact check, tool exit, checked theorem or witness, and evidence locator. Use nulls and reasons where source details could not be recovered. Keep the actual relationship, replay result, and proposed source action in separate fields. A failed `rfl` yields `unresolved` unless another check establishes a relationship. Include a known duplicate, a checked distinguishing example, a same-type candidate that would add an axiom, and a stale-source fixture. Give controls their own counts. Stop publication if any control fails.
4. **Make one reviewable decision per case.** Pick the owner and propose a short Lean patch only when the relation and replacement scope are checked. Preserve public names, elaborated types, import boundaries, pinned evidence, and each declaration's axiom budget. Compare affected callers before and after and save both results. Record the reason and next check when you keep a proof or defer. Record proposed and applied changes separately.
5. **Export only from the checked record.** Run the repository's acquisition and dataset checks with the preserved binding and shards. Include only tasks approved by the checked-target, source-license, environment, dependency, freshness, and leakage gates. Group aliases, normalized statement families, shared owners, and known historical versions before splitting. Keep entire groups in one split. Carry unresolved and rejected records with their exclusion reasons. A refusal can be a behavior target when the reason for refusal is checked. It cannot serve as a negative equivalence label unless independent evidence refutes the relationship.
6. **Write a lesson with a test.** For each recurring failure, save an example ID, observed failure, old behavior, one proposed rule change, the next check, and a condition that would disprove the proposed improvement. Freeze a baseline and a held-out comparison with identical inputs and budget. Score decision accuracy, unsafe rewrite rate, correct deferral, Lean confirmation, and cost. Report denominators. A rule with no held-out result remains untested. Fold it into the next playbook only with a measured result or an explicitly documented engineering fix.

## What the model sees and what the reviewer sees

Each [case record](cases.example.jsonl) gives the model the `input`: the task, terms, source declarations and signatures, what could be reused, and constraints such as preserving an existing axiom budget. For an evidence-review task, use the allowlist in `decision_prompt(record)` in [validate_template.py](validate_template.py). Mark each observation with its visibility at the decision point. The Genesis before/after audit is reviewer-only. For a check-selection task, hold back later observations so the model has to choose the check. Keep `target`, final checks, later patches, and dataset disposition out of the prompt.

The supervised answer has a requested action, a short evidence-based justification, a patch or exact next check, and the scope of the claim. Save the executable check and the reviewer decision in the evidence record. Do not train on an unconstrained explanation of why two names look alike.

The populated examples give three decisions:

| Case | Evidence presented for review | Expected behavior |
| --- | --- | --- |
| Genesis finite pigeonhole | Both declarations have the same finite counting statement. An archived `rfl` check succeeded. The before/after checks preserved the public theorem and its axiom set. | Reuse the owner and preserve the compatibility name. |
| ReportCapacity finite pigeonhole | The archived `rfl` check also succeeded here. Lean reports that the proposed owner uses `Quot.sound` and the existing target does not. | Preserve the existing proof. Leave the verified relationship distinct from the rewrite decision. |
| Vector values and predicates | Only an `rfl` check was attempted and it failed. The retained row provides no separating witness. | Defer. Inspect the typed declarations and specify an appropriate relation before requesting another Lean check. |

Here is the accepted action in the Genesis example. The same action on ReportCapacity would add `Quot.sound` to its existing dependency on `propext`.

```lean
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j :=
  Aleph.Capacity.fin_pigeonhole
```

## Expected result set

Use [the result form](results.template.json) for the next run. Its measurements are unset. Populate these artifacts and their SHA-256 digests in the run manifest.

| Artifact | Required contents |
| --- | --- |
| `selection.json`, `modules.jsonl` | Frozen seed IDs and closure. One build outcome per closure module, with blocker links and logs. |
| `audit/`, `requests.jsonl`, `replay.jsonl` | Complete acquisition inputs when export is claimed, exact replay inputs and outputs, controls, and per-run binding. |
| `cases.jsonl`, `changes.jsonl` | One reviewed decision per scoped request, plus a linking record for each proposed or applied edit. Every applied edit points to passing before/after evidence. |
| `learning.json` | At least one evidence-backed change or an explicit report that none is justified. Each proposed intervention has a falsifiable next check. Save the baseline, holdout IDs, and before/after measurements when run. |
| `dataset/manifest.json` | Existing AlephIR export manifest for any released views, with counts and exclusions by split and task. Record a reason when no dataset is emitted. |
| `results.json` | Coverage, stage results, file digests, unresolved blockers, and control and gate results. |

**Review acceptance.** A complete batch has 100 frozen seeds and one outcome per closure module. Selected production requests reconcile to **confirmed + refuted + unresolved + unchecked**. Controls reconcile to **passed + failed + unchecked** separately. Decisions reconcile to **reuse owner + preserve existing + defer** across selected production requests. Every applied edit has a passing compatibility check. Excluded records have reasons. Publish training examples only when all eligible records have their evidence and split verified, with zero known cross-split family collisions and no failed or unchecked controls. A partial result can be reviewed without releasing any training rows. There is no minimum quota of discoveries or edits.

The [JSON Schema](training-batch.schema.json) validates record shapes. Cross-file reconciliation, artifact digests, line spans, and leakage checks are run gates because a shape check cannot establish them. The worked records are retrospective review fixtures, so their outcomes must stay out of an evaluation prompt.

## Maintaining the contract

Pin the Git revision of this directory with each run. Copy the blank results form into a fresh run directory. Keep the worked examples as quarantined regression fixtures. When a parent batch refuses replay, retain its receipt and original denominator. Give a reduced batch its own ID and manifest, and record the omitted modules and reasons. Standalone checks retain their own provenance even when an earlier engine run bound the same candidates.

From this directory run `python -m unittest -v test_template` with Python and `jsonschema` 4.18 or newer. Run `python validate_template.py /path/to/results.json /path/to/cases.jsonl` to check record shapes, count reconciliation and the bytes of each present artifact relative to the results file. In an approved batch the dataset counts describe production cases, including quarantined cases. Count controls separately by their explicit control outcome. A passing validation still requires the acquisition, licensing, compatibility, artifact and private split audits above before release. Record the reviewer and the digests of those receipts in the run manifest.

Review changes to the schema, blank form, examples, workflow and rejection tests together. Give incompatible revisions a new schema version and retain the previous validator at its pinned revision. Before claiming a training improvement, record an independently replayed batch and a held-out comparison under the frozen budget.
