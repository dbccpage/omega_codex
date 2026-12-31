# AlephIR acquisition and training-data export (phase 10.1D/E)

AuthorityEffect: None. A record here is evidence about declarations in one
corpus generation under one Lean environment; nothing is promoted, deleted or
rewritten in the corpus.

## `aleph-ir acquire`

```
aleph-ir acquire --audit AUDIT_DIR --out OUT --source-revision REV --acquired-at RFC3339 \
  [--license-spdx ID] [--license-file F] [--independent-check KSAME.txt]
```

Reads `AUDIT_DIR/audit.json` and the export shards it names. Refuses:
`partial-cluster-list` (audit listed fewer clusters than `clusters_total`: rerun the
audit with a larger `--cluster-limit`), `input-changed` (a shard no longer has the
SHA-256 the audit recorded), `member-not-in-export`.

Writes `relationships.jsonl` (`aleph_ir.acquired-relationship/v1`), `families.json`,
`manifest.json` (input and output hashes, counts). Byte-reproducible for equal inputs.

* **Representative edges.** A cluster of n members gets n-1 edges (representative to
  each member), never n(n-1)/2. T100: 1,333 edges instead of 9,348.
* **References, not copies.** Statements and proofs are referenced by
  `expr-merkle/v1:` content address; no proof is copied.
* **Relation** (closed set): `EXACT_STATEMENT` (statement address and level params
  equal), `DEFINITIONALLY_EQUIVALENT_TYPE` (kernel-definitional, promoted, bound),
  `COMPATIBILITY_ALIAS` (value is a constant naming the other member),
  `REFUTED_RELATIONSHIP` (verified separating counterexample), `STRUCTURAL_CANDIDATE`
  (same key, not replayed or not bound), `UNRESOLVED`. Reserved and never emitted
  without a checker: `PROPOSITIONAL_EQUIVALENCE`, `IMPLICATION`, `SPECIALIZATION`,
  `GENERALIZATION`, `EQUIVALENT_VALUE`, `PROOF_REUSE`.
* **State:** `VERIFIED_RELATIONSHIP` only from a bound, promoted verdict; replayable but
  unreplayed pairs `VERIFICATION_PENDING`; clusters outside the replay scope
  (non-theorems) `SEARCH_ONLY`.
* **Families** are built only from verified edges of one binding manifest (union-find,
  smallest name as root). Same-name members realized in two modules (`eq_1`,
  `congr_simp`) are skipped and counted, never paired with themselves.
* `--independent-check`: rows `KSAME a b k=v` from a second Lean check
  (`dupcheck/DupCheckKernelV2.lean` style) are attached per edge.

## `aleph-ir dataset`

```
aleph-ir dataset --acquisition ACQ --out NEW_DIR --split-seed SEED \
  [--source-root PROJECT] [--revocations ids.txt] [--obstructions obstructions.jsonl]
```

Refuses `acquisition-changed` (relationships or families no longer match the
acquisition manifest) and `dataset-exists` (a published dataset is never overwritten).

**Admission** (`aleph_ir.training-admission/v1`): a task record is
`TRAINING_ELIGIBLE` only when every check holds: relationship verified, task target
checked, provenance complete, license allowed, axiom policy (propext, Quot.sound,
Classical.choice), environment bound, split assigned, no split leakage, dependencies
available, evidence fresh, not revoked. Any failed check gives `QUARANTINED` with the
failed checks listed; a revoked relationship gives `REVOKED` to every record it
supports.

**Tasks.** A existing-theorem recognition (one per verified edge in a theorem family),
G consolidation (one per family), H obstruction recognition (from an obstruction file:
admitted only when the log is present with the recorded SHA-256 and was observed on the
acquisition's source revision). B, C, D, E, F are empty and the manifest says why (no
checker, no relevance judgments, no refuted relationship).

**Views** from the same task records: `sft`, `retrieval`, `ranking`, `preference`,
`verification` (every relationship, quarantined unless verified). An empty view
carries its reason (`preference`: no justified preference criterion).

**Splits.** Leakage groups = union-find over family, statement address and L2a key;
split = SHA-256(`split/v1`, seed, group) mod 100: below 80 train, below 90 validation,
else test. The manifest reports `family_pairs_across_splits` and the same count if
split by module (T100: 0 versus 25). Semantic non-leakage is not established
(renamed restatements with other normal forms, shared proof templates, historical
versions are not detected).
