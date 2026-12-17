# MUSE-IR-004 — Distinctions

AuthorityEffect: None. Research evidence, not a new authority edge.

CP2 owns the finite deterministic quotient solver and independent receipt
checker. CP3 supplies a separate unbounded-word theorem and finite fibre
tests. CP4 exercises CP2 through a fixture adapter: ordered tuple observations
are encoded as canonical JSON strings and probe membership as a separate
boolean readout. Explicit absorbing refusal states remain distinct from
CP2's partial-operation refusal semantics. No legacy CP4 checker or receipt
is authoritative.

Replay from repository root:

```sh
python3 omega_engine_one_aleph_ir/distinctions/counterexample.py
python3 -m unittest discover -s omega_engine_one_aleph_ir/distinctions/cp2 -p 'test_*.py'
python3 -m unittest discover -s omega_engine_one_aleph_ir/distinctions/cp3 -p 'test_*.py'
python3 omega_engine_one_aleph_ir/distinctions/cp3/regression.py --heldout
python3 -m unittest discover -s omega_engine_one_aleph_ir/distinctions/cp4 -p 'test_*.py'
python3 omega_engine_one_aleph_ir/distinctions/cp4/transfer.py
python3 omega_engine_one_aleph_ir/distinctions/cp4/attacks.py
python3 omega_engine_one_aleph_ir/distinctions/cp4/run.py
lean omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean
```

The original Lean report names 4.35.0; the root repository pin may differ.
Recheck the theorem and axiom inventory under the actual pinned toolchain.
Historical checkpoint metrics are not receipts for the integration repair.
The integration changes are pending executable replay; do not promote them
on the strength of the original author runs. The finite-alphabet threshold
is a mathematical argument, not a cardinality theorem checked by the
current Lean file.
No atlas packet, campaign binding repair, reader trial, or general
encoding-variant equivalence is claimed here. Fixed named probes are
minimal in the stated word family, not a general storage lower bound.
