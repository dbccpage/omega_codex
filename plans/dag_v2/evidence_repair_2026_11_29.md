# Current DAG evidence and pilot repair

The source for this repair is main at `c216f621531ccee9e616b44c738758c76a24adf9`.
The graph retains 4,802 claim IDs and 11,231 edges. The Rust relocation and
flattening inventories determine the current paths. The later Chalmers S3
test is checked against its explicit Cargo target.

[The repair record](../../dag/v2/receipts/evidence_path_repair.json) retains
each previous path and digest alongside the current binding. It records
2,535 bindings with identical bytes and 703 bindings requiring re-review.
An approved node with changed evidence becomes `NEEDS_RE_REVIEW`.
Original proof receipts and the original migration receipt retain their bytes.

DER-16579 and OWE-3300 had stale statement hashes. Their existing statements
agree between v1 and v2. The repaired hashes bind that text. Six new subject
reviews cover DER-16579, OWE-10709 through OWE-10712, and OWE-11005. OWE-3300's
path edit and OWE-6191's arity-three counterexample required renewed subject
classification. Classification describes the claim's subject and scope.

The [raw source transitions](../../dag/v2/receipts/raw_source_binding_updates.json)
identify 18 ready-followup bindings and five Grade Two bindings whose Rust
module paths changed in the math crate move. The checker requires the original
ledger digest, the same node, artifact slot and Cargo target, and the digest of
the current wrapper bytes. Each node retains `LEGACY_UNATTESTED`. Execution
receipt replacements continue to require their own recorded runs.

The workspace and checks_g07 Cargo manifest moves also changed inputs to the
three F2 executions. The [successor receipt ledger](../../dag/v2/receipts/receipt_binding_updates_v4.json)
binds the v5 runs for DER-9702, DER-9703 and DER-9705. Each target ran six tests
with Lean mutations enabled at `017b6590ab607e594af68511d0890b2e24325b77`.

Run the recorded-binding check and taxonomy checks from the repository root.

```powershell
python -m dag.v2.tools.repair_evidence_paths
python dag/taxonomy/catalogue.py check
python dag/taxonomy/catalogue.py check --v2-root dag/v2
```

[The original pilot manifest](pilot_source_manifest.json) retains the eleven
bindings at `e62b834471eaa85453fb23fa0e4a9fc5ec48e070`.
[The current pilot manifest](pilot_current_manifest.json) selects a fresh
source edition after the evidence repairs. The reader builder chooses the
current manifest when available and the original one on historical revisions.
Three original teaching guides use the same example in Prose and Math, with
source spans and separate evidence limits.

DER-52 explains a Boolean triple obstruction. Its Rust pairwise fixture and
Lean triple theorem have different scopes. DER-49 retains the discrepancy
between general matrix prose and its narrower registered Lean identities.
OWE-3665 explains the order-preserving score shift and the open bridge.
T7-CMP remains pending human reader responses. T7-COR's correction and
immutable-edition controls remain part of the automated pilot tests.

The strict graph gate still requires individually reviewed edge terms and
current execution evidence. This repair supplies file bindings and subject
classification. The local library backfill remains paused.

At the initial repair head, the Rust store check passed schema and source
hashes, bidirectional links, deductive acyclicity, supplied terms and stored
Lean evidence. It reported 15 Rust-receipt failures and eight stale
claim-correspondence reviews. The
[receipt and review follow-up](receipt_review_repair_2026_11_29.md) repairs
those bindings with retained-byte verification, three current replays and
eight source reviews. Edge terms approval remains open.
