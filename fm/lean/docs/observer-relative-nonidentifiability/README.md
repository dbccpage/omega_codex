# ObserverRelativeNonidentifiability — staging receipt (slice 2, relocated)

> **Repair note (PR #1458 docs repair, AuthorityEffect: None, nothing
> pushed by this repair).** Critical finding addressed in staging: PR
> #1458 (branch `arlo/observer-nonidentifiability`, head
> `1f2fe5c8717c9013ecb75a641709bd25d2b06554`) overwrote the repo-root
> `README.md` with this staging receipt and added a repo-root
> `CROSSWALK.md` (both verified byte-identical to the local `stage/`
> copies). This receipt and the crosswalk are relocated here, to
> `fm/lean/docs/observer-relative-nonidentifiability/README.md` and
> `fm/lean/docs/observer-relative-nonidentifiability/CROSSWALK.md`.
> The repo-root `README.md` is restored by overwrite from `main`
> (staged in the repair workspace at `repair_stage/README.md`, not a repo path; see `repair_stage/DELETIONS_OWED.md` there
> for provenance, size, and hashes); deletion of the repo-root
> `CROSSWALK.md` is owed and ledgered there (connector cannot delete).
> Theorem count below (36) is as staged in slice 2 and re-counted from
> the staged module source during this repair; if sibling repairs change
> the module, re-verify the count and axiom census before pushing.

AuthorityEffect: None. Originally staged unpushed; subsequently pushed
as PR #1458 (see repair note above). Slice-2 main pin
`d54ac5a1afea9b48b35f5f01d1b70d388d4c21af`; toolchain
`leanprover/lean4:v4.33.0` (repo pin), also checked under v4.35.0.

## Staged tree (mirrors repo paths)

- `fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean` —
  new module, 638 lines, namespace
  `Aleph.Discovery.ObserverRelativeNonidentifiability`, **no imports**
  (core/Init only), no `sorry`/`admit`/`axiom`/`native_decide`/`Float`,
  `set_option autoImplicit false`. Address `0.2.3.1.7` is a proposal.
- `fm/lean/Aleph.lean` — verbatim copy of fetched aggregate
  (fetched aggregate, 578 lines; local fetch record `raw/Aleph.lean.txt` in the staging workspace, not a repo path) plus exactly one line after
  `0.2.3.1.6.Diagnostics` (line 67):
  `import Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»`.
  Verified: `diff` against fetched aggregate = that single added line.
  Aggregate itself not compiled (exact-tree build fenced; 480 owner
  modules not staged locally).
- `fm/lean/docs/observer-relative-nonidentifiability/check_observer_nonident.py`
  — exact controls (location is a proposal; no Aleph controls convention
  recovered in slice 1, so staged in the sibling `docs/` folder).
- `fm/lean/docs/observer-relative-nonidentifiability/AXIOM_AUDIT.txt` —
  `#print axioms` output, 4.33.0 (byte-identical under 4.35.0).
- `fm/lean/docs/observer-relative-nonidentifiability/CROSSWALK.md` —
  14 claims, relationship vs verification status separate,
  counterexample search. (Relocated from repo root in the PR #1458
  docs repair; see repair note above.)
- `fm/lean/docs/observer-relative-nonidentifiability/README.md` —
  this receipt. (Relocated from repo root in the PR #1458 docs repair;
  it must never overwrite the repo-root `README.md`.)

## Theorems (36)

C2: `sampled_presentations_do_not_certify_constancy`.
C4: `witness_not_distinguishes_self`, `trivialWitness_distinguishes_nothing`,
`reported_distinction_witnessed`.
C5/C14: `transcript_M0`, `transcript_M1`, `transcript_agree`,
`forward_changes_M0`, `forward_changes_M1`, `reverse_constant_M0`,
`reverse_changes_M1`, `reverse_answer_disagree`,
`schema_shape_instantiation`, `no_decoder_from_transcript`,
`no_decoder_over_uncoupled_class`.
C3: `forward_change_settles_neither_reverse`,
`reverse_change_does_not_entail_forward_change`.
C7: `identifiable_iff`, `not_identifiable_of_two_values`,
`not_witness_identifiable_of_distinguishable`,
`witness_identifiable_of_identifiable`, `residual_empty_of_empty_class`,
`empty_class_not_identifiable`, `singleton_class_identifiable`,
`transcript_residual_not_identifiable`, `witness_identifiable_not_exact`.
Coupling boundary: `M1_coupled`, `M0_not_coupled`,
`coupled_transcript_identifiable`.
C9 (definition + degenerates, sharp theorem OPEN):
`empty_extension_completes_of_identifiable`,
`constant_cost_every_completion_minimum`, `empty_after_no_completion`,
`total_relation_trivializes`.
C10: `one_bit_receipt_separates_pair`, `constant_receipt_fails`,
`one_bit_cannot_separate_three`.

Definitions/structures: `DirectedPresentation`, `sampledForward`,
`WitnessProcedure`, `neWitness`, `trivialWitness`, `ForwardValue`,
`ReverseValue`, `FiniteModel`, `transcript`, `reverseAnswer`,
`reverseChanges`, `forwardChanges`, `M0`, `M1`, `Residual`,
`Identifiable`, `WitnessIdentifiable`, `Coupled`, `CompletionProblem`,
`Completes`, `IsMinimumCompletion`, `CompletesUpTo`.

## Receipts (commands run from the staging tree root, mirroring repo paths)

```
~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean \
  fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean   # exit 0
~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean   # exit 0
diff <4.33.0 axiom output> <4.35.0 axiom output>                    # identical
python3 fm/lean/docs/observer-relative-nonidentifiability/check_observer_nonident.py
# PASS 65642 exact checks; uncoupled=NOT-IDENTIFIABLE coupled=IDENTIFIABLE residual=[0, 1]
diff <fetched Aleph.lean aggregate> fm/lean/Aleph.lean   # exactly one added import line
```

- Axiom census reconciled: 36 theorems in source = 36 `#print axioms`
  lines = 36 unique = 36 output lines. Profile: **28 axiom-free,
  8 `[propext]`** (`schema_shape_instantiation`,
  `no_decoder_from_transcript`, `empty_class_not_identifiable`,
  `singleton_class_identifiable`, `coupled_transcript_identifiable`,
  `empty_after_no_completion`, `constant_receipt_fails`,
  `one_bit_cannot_separate_three`), 0 `sorryAx`, no `Classical.choice`,
  no `Quot.sound`.
- Import boundary: module has zero import lines, so no forbidden root
  (`Mathlib`, `Batteries`, `Aesop`, …) and no unresolved `Aleph.*` import
  can occur; grep clean. The one aggregate import added resolves to the
  staged file by construction.
- Controls scope: exhaustive over 16 finite `Bool→Bool` models, all
  2^16 admissible subsets (C7 criterion), all decoders/receipts for pair
  and three-value cases, C9 degenerates. Able to fail: mutant with
  `M1` reverse flattened exits 1 at reverse-disagreement assertion.
  Positive detection: coupled subclass flips verdict to IDENTIFIABLE.
  Controls verify finite scope only; general-type theorems are
  kernel-checked, not Python-checked.

## Fences / not done

- Joint co-import with owner modules not run: owners' dependencies
  (`FiniteDecoder`, `PrimitiveDifference`, `Reports`, `Refinement`,
  `Observation`, `ReportFiberDescent`, `InstitutionRecovery`, …) were not
  fetched in slice 1, so owners are not locally compilable here.
  Instantiation is standalone; relationship to owners is statement-level.
- Exact-tree `lake build Aleph` not run; aggregate staged, not compiled.
- C9 sharp minimum theorem OPEN (missing Terms in CROSSWALK/module §7);
  C8 irreducibility OPEN; C1/C11/C12-product/C13 not formalized.
- Address and controls location are proposals for Jeremy.

## Repair addendum (2026-12-16, supersedes census above)

Per PR #1458 review: module now 868 lines, **45 theorems**, exactly one
import (`Aleph.«0.0.0.0.3.Obstruction»`, owner theorem `O_blocks_factors`
specialized for the no-decoder results). `WitnessIdentifiable` requires
nonempty admissible class (vacuous agreement is `WitnessAgrees`, distinct
from identifiability; inconsistent evidence is a separate verdict).
`CompletionProblem` carries original `admissible` + `restricts` (no new
models/answer values). Identity theorem
`empty_extension_completes_of_identifiable` removed. C9: conditional
minimum existence for Nat cost proved
(`exists_minimum_completion_of_exists_completing`); uniqueness refuted by
concrete two-minima countermodel; completing-extension existence,
separating cost/equivalence remain OPEN. Receipts: Lean 4.33.0 and
4.35.0 exit 0 in fetched owner closure, identical axiom output
(31 axiom-free, 12 `[propext]`, 2 full standard, no sorryAx);
Python controls PASS 327,805 exact checks. Exact-tree aggregate
`lake build Aleph` not run locally — CI-owed.
