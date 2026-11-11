# Was today's involution work already in Genesis? (2026-11-11)

Short answer: **yes, almost all of it.** The Genesis Lean (19L57G1, copied in omega_codex at `atlas/finite_obstruction_calculus/genesis/lean4/Derivation/`) and its integration into the DAG already contain every substantive theorem in today's trial file. Today's work added framing and one cross-link (the double cover), not new mathematics.

Files read in full: `Derivation/Basic.lean`, `Derivation/PrimDiff.lean`, `Derivation/Apartness.lean`; opening and the Tri theorem of `Derivation/Breaking.lean`; `H3V7N5QF/Basic.lean` (seed). Integration verdicts are from `research/integration/legacy_2026-11-09/claim_registry.json`.

## What the legacy files already prove

| Legacy file | Content relevant to the involution | Registry verdict → Codex home |
|---|---|---|
| `Basic.lean` | regime model (data counted, not named; dedup insertion). Nothing on involution | no claims registered |
| `PrimDiff.lean` | A1..A5 readings; `D2`, `S2`; census of irreflexive Bool relations; `swap_carries_D2_to_D2rev`, **`swap_twice_restores_D2`** (the involution); `swap_auto_of_S2_not_of_D2`; **`oriented_rigid`**; **`symmetric_no_equivariant_classifier`** (an invariant observer is constant); **`repetition_no_new_content` / `repetition_new_occurrence`** (repetition is a new occurrence, never an identity); **`multiplicity_invisible_to_presence`** | DUPLICATE → `PrimitiveDifference.lean` (DER-01), `TorsorAndOperations.lean` (DER-02); readings matrix → DER-103 `NineReadings`; occurrence → DER-86 `OccurrenceLadder` (`multiplicity_invisible_event`, `repetition_new_record_same_observable`) |
| `Apartness.lean` | positive apartness; `orientations_same_apartness`; **`oriented_preserver_unique`** (only id keeps the orientation); **`apart_preserver_pair`** (only id and swap keep the symmetric difference) | DUPLICATE → `TorsorAndOperations.lean` (DER-02); prices → DER-90 |
| `Breaking.lean` | a *declared* fixed-point-free involution; ceiling stated up front: "gives a two-cycle through each supplied element. That is all." No inhabitance law (`emptyBreak`), no single-orbit law (4-element model); earlier claim "two_arises derives two-ness" **withdrawn as false**; `no_fixed_point_free_involution_on_Tri` | INTEGRATE_LEAN (specialised) → `LocalGlobalObstruction.lean` |
| `PrimitiveCats.lean` | `not_not_d2_auto`, `s2_swap_isRelAuto`, D2 initial | → DER-102 `PointedInitiality` |
| H3V7N5QF `Basic.lean` (seed) | `bra_not_refuted`, `bra_not_derived`: from `arb` the symmetric `bra` is neither derived nor refuted, so the swap-as-symmetry is not forced by the seed | DUPLICATE → DER-02 |
| 19L57G1 `research/admission_sign_shadow` | exchange is a free involution; characters exactly trivial and sign; nontriviality imported | REFERENCE (not in DAG) |

## Today's trial file, theorem by theorem

| Trial theorem | Status |
|---|---|
| `trivialModel`, `subsingleton_invol_id` | reconstruction (`Breaking.emptyBreak` ceiling; `PrimDiff.no_witness_on_subsingleton`; DER-45) |
| `moved_gives_two`, `moves_irrefl/symm/witnessed` | reconstruction (`Breaking.two_cycle`, `ne_image`) |
| `D2_preserver_is_id`, `D2_not_symm` | reconstruction (`PrimDiff.oriented_rigid`, `Apartness.oriented_preserver_unique`, DER-02 `D2_automorphism_trivial`) |
| `invariant_recognition_collapses` | exact duplicate (`PrimDiff.symmetric_no_equivariant_classifier` = DER-01 `no_invariant_unary_separator`) |
| `again_not_decodable` | reconstruction (`PrimDiff.multiplicity_invisible_to_presence` + `repetition_new_occurrence`; DER-86) |
| `char_classification`, `both_characters` | reconstruction (ASS-02, not integrated) |
| `cross_twice`, `once_is_a_difference` (word form) | restatement of `swap_twice_restores_D2` as rewriting; trivial |
| `moved_of_ne_id_list`, `transp`, `wir_gives_invol` | not found as stated; trivial (transposition from any a ≠ b with DecidableEq) |
| `right_inverse_is_s` | not in the Codex; textbook uniqueness of inverses |

## What is new today

1. The double-cover link: involution = deck/fibre; nontrivial cover needs loops (DER-15, DER-155, OWE-20, sign_tower w₁, ASS-01..03). A synthesis of existing nodes, no new theorem.
2. The ledger audits of the Gemini and Koroviev/Behemoth/Woland rounds (prose).
3. Three trivial or textbook lemmas (transposition, moved point under decidability, uniqueness of inverses).

## The Involution Trial v8 (Koroviev, Behemoth and Woland), checked

The full transcript is Jeremy's thread message of 2026-11-11 07:58 UTC; only the result is kept here.

- v8 agrees with the Codex: law ≠ nontriviality (trivial model), s ≠ s² metatheoretic, the involution is a fold of iteration or sits on a carrier. That is `Breaking.lean`'s ceiling and `PrimDiff`'s A1/A3 split, reached again from the algebra side.
- No false sentence found in v8 R1–R3.
- **Gap in Ledger v7:** it owes "judgmental sameness of occurrences" (the type half) but not **token distinctness** (the second s is a further occurrence). That is `PrimDiff.repetition_new_occurrence` / DER-86 `Occ`, and it is a debt.
- **"Whether iteration is admissible":** in the DAG it is already admitted. The Lean host (`S0_lean_core_host`) supplies inductive ℕ; DER-182 `Reach` is iteration; OWE-04's M3 (external step index) is the named unfreezing by iteration; DER-56 shows a period-2 orbit gains nothing new after step 2. Which iteration: ℕ with zero (Lean `Nat`), i.e. N owes a zero, per v8 R3. Nothing new is needed unless Jeremy wants the host's ℕ named as its own admission.

## Recommendation

No new DER node from today: it would duplicate DER-01/02/86/102/103. The only genuine gaps are integration of existing Genesis work:
- ASS-01..03 (`admission_sign_shadow`, REFERENCE) as a DER node: the sign character is imported, not forced.
- Optionally, an OWE naming "iteration (host ℕ) as an admission", so the dependence that v8 found is explicit instead of hidden in S0.
Next free ids: DER-196, OWE-64 (DER-195 is in PR #45; OWE-62..63 are taken on branch `claude/project-thread-ew4zds`). Nothing reserved.
