# The beginning of the Cosmos and its first 50 steps

Research note, 2026-11-11. Status: the Lean statements of sections 1 to 3 are registered as DER-333 (`lean4/WitnessedDifference/Beginning.lean`, page `docs/wdp_beginning.md`). The table of 50 steps is the reading order of this note. It adds no edge between existing DAG nodes, and its tags (ADMIT, FORCED, TIE, PRICED) are the note's, not DAG statuses.
Decision recorded 2026-11-11: the one-way pair comes first, and the both-ways pair is admitted at step 15, as the DAG orders it.
Sources read for the note: omega_codex main `7e3b452` (DAG; audit `2026-11-05_minimal_chain`; `docs/`), Genesis 19L57G1 `217130a` (thinghood, oriented_boundary, s9_obligations, priced_admissions, and the atlas copy of `lean4/Derivation`), the WDP chapter nodes, and the repo catalog.
Lean: the registered module (35 theorems, Lean 4.33 core; 27 with no axioms, 7 with `Quot.sound`, 1 with `propext` and `Quot.sound`). `CosmosBeginningChecks.lean` in this folder is the check file the note was first written against (30 theorems) and is kept as the source record.

## Answers first

1. **How a cosmology looks with no container.** It is written as occurrences and the gluing of their ends. Places are not given first and then filled; a place is a class of glued ends. Two rules keep the container out: no place that is not an end, and no claim that changes when the places are re-housed. The language we write in is a container, it is ours and not the Cosmos's, and it is the first thing admitted.
2. **What begins.** One occurrence whose two ends are not glued together. The bill is three lines: the host language, one occurrence, and that its two ends are not glued (the host's "two"). Two points, their difference, the relation between them, the absence of any self-relation and direction all follow, and the result is the initial object: it maps in exactly one way into everything that has an asserted pair.
3. **Is the next step forced?** No. What is forced is every consequence of what has been admitted. A step is never forced by the state it leaves, because that state already satisfies its own bill; a law of succession would force one, and such a law is itself an admission that nothing derives. Each step that is admitted has the form of the beginning again: a one-way difference with no loop.
4. **The first 50 steps** are below: 12 admissions after the host, 33 forced consequences, 3 ties that nothing yet breaks, 2 that are priced by a logical principle. The last one ends on an open edge.

Words used with one meaning throughout:

| Word | Meaning here |
|---|---|
| bill | the list of admissions made so far |
| ADMIT | a new line on the bill, with a countermodel showing the bill so far does not give it |
| FORCED | a checked Lean theorem that speaks only of what is on the bill at that point; it holds in every model of the bill (the audit's tag `Forced`, `0_README.md`) |
| TIE | two or more non-isomorphic continuations, none selected by the bill |
| PRICED | shown equivalent to a named logical principle, which is neither derived nor refuted here |
| step | a position in the order of dependence, not a moment. The numbering 1 to 50 belongs to the telling |

Nothing below is a statement about a physical system. Steps 1 to 50 are formal distinctions and structural obstructions, with operational specifications in rungs 6 and 7. No step is a performed witnessing.

## 1. No container: how it looks mathematically

### 1.1 What a container is

The audit fixed the word (`4_priced_containers.md`): a declared carrier, state tuple or store into which a step writes or from which a predicate reads. Genesis gave the test (`oriented_boundary`, OB-KIND): a container exists before its contents; an order or relation exists only with its contents. So the test is one question: **can it be stated empty?** A type `X` can. A relation with its pair cannot.

### 1.2 The host is a container and stays one

Every formal object is typed, and a type passes the test: it can be stated empty. So no formal telling is container-free. The audit reached the same wall from the cost side: the price ledger needs a host, that host needs a ledger, and the regress stops at the unpriced metalanguage, which is Supplied (`4_priced_containers.md`, question 5). The posture was already written in PO-035 ("zero-container relational spacetime", TFQ-0608), whose DAG scope note says its Lean module carries no identity. What follows gives the posture three statements that compile.

Write a presentation as a quiver: occurrences `Oc`, places `V`, and two end maps `s t : Oc → V`. The relation is `qRel s t x y := ∃ o, s o = x ∧ t o = y`.

**Rule 1, support.** No place that is not an end.

```lean
def IsEnd (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v
def Supported (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

theorem unoccupied_unrelated (h : ¬ IsEnd s t v) :
    (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v)
theorem ofEnds_injective : ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w
theorem ofEnds_onto_iff_supported : (∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t
```

An empty place is related to nothing. When every place is an end, the places are exactly the ends modulo gluing. The carrier is then derived data: occurrences, and a relation saying which ends are the same. That is "difference first, identities of participants second" (README) as a construction.

**Rule 2, re-housing.** No claim may change when the places are moved along an injective map.

```lean
theorem rehouse_rel (hj : ∀ x y, j x = j y → x = y) (x y : V) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j x) (j y) ↔ qRel s t x y
theorem rehouse_irrefl (hj : …) :
    Irrefl (qRel (fun o => j (s o)) (fun o => j (t o))) ↔ Irrefl (qRel s t)
theorem rehouse_outside (h : ∀ x, j x ≠ v') : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v'
theorem merge_makes_loop (h : j (s o) = j (t o)) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j (s o)) (j (s o))
```

Example: the single edge from one end to the other, housed in 2 places or in 2 million, has the same facts; the extra places are unoccupied and related to nothing. A map that merges the two ends is a different thing: it is an identification, it makes a loop, and DER-87 shows nothing but removal repairs it.

This is the move of background independence in general relativity (points carry no identity of their own; only relations do), made for a finite host. It is an analogy, not a derivation of anything physical.

### 1.3 "In it, but not in it"

"In" has two meanings. To be **in a container** is to be an element of a place set given beforehand. To be **in the Cosmos** is to be an occurrence among occurrences, with ends glued to others. With rules 1 and 2 the first meaning has no content and the second is all there is. Three results already on main say what follows for anyone inside:

| What it says | Where |
|---|---|
| From inside a symmetric pair no procedure that only observes can say which side it is on; only a query indexed by an outside referent can | `mirror_non_identification`, `observation_only_outputs_agree` (DER-04) |
| An observer is a readout, and a readout sees classes, never the carrier | `zeroRel_equivalence`, `classOf_eq_iff_zeroRel` (DER-05) |
| No evaluator inside represents its own diagonal; the whole is never one of its parts | `diagonal_non_exhaustion`, `tower_persists` (DER-17) |

So there is no view from outside except the host's, and the host's is ours.

### 1.4 Beginning, step and time without a container

- **Beginning** is not the earliest moment. It is the initial object: the one that maps in exactly one way into every other (`d2_initial`, DER-102). It is not left behind; step 9 below shows it sits injectively inside every later difference.
- **Step** is a one-way difference between states (step 36).
- **Time** is the retained order of admissions. Its arrow comes from accumulation, not from a clock (`strict_measure_no_return`, DER-18). Genesis records that an order is an admitted symmetry-breaking witness, not a container, and that the admission order is not readable from inside without an admitted distinguisher (`oriented_boundary/CLOSURE.md`; that tree's discharge of SF-OPEN-A stays withdrawn).

## 2. What begins, and the bill

| Line | Admission | Why it is not given by the lines above | Price |
|---|---|---|---|
| H | The host: Lean 4 core (types, functions, equality, `Bool`, quotients; `propext`, `Quot.sound`). OWE-01 | Nothing is above it | Cannot be priced from inside (audit file 4, question 5) |
| B1 | One occurrence, a token `o` | With no occurrence `false ≠ true` is statable and nothing is witnessed: `ne_statable_without_events` (DER-86) | One token |
| B2 | Its two ends are not glued | Glued ends are a loop on one point; a law with no instance also fits one point: `instance_without_law_allows_singleton`, `law_without_instance_allows_singleton` (DER-45) | The host's `false ≠ true`. "Two" is the host's |

B1 and B2 are the supply that OWE-02 names, in occurrence-first form, with the sharpening of DER-331: the relation need not be supplied. DER-333 has no edge from OWE-02, as DER-331 has none, because no theorem takes that supply as a term. B2 is where irreflexivity is paid: a quiver relation is irreflexive exactly when no occurrence has its two ends glued (`irrefl_iff_glue_separates`, DER-331). The law has not gone away; it has become a statement about ends.

**"Two" is admitted, not derived.** Genesis withdrew `two_arises` (`Breaking.lean` header): a fixed-point-free involution gives a two-cycle through each supplied element and nothing more, and "the primitive assumes the distinction it is sometimes said to produce". Nothing found since goes beneath this.

What follows from H, B1, B2 with no further line (steps 3 to 13 below): two points; they differ; no place but the ends; the least relation; no loop; one-way; initial; embedded in every later difference; destroyed by gluing; the only sound kind of law; readable in principle.

Comparison, with task and measure stated. Task: reach a pair with `a ≠ b` from an asserted edge. Comparison class: tellings in Lean core. Cost measure: number of non-host Supplied items. The audit's chain (`6_minimal_chain.md`) uses two after the host (carrier with relation, points and witness; then irreflexivity). The occurrence-first telling also uses two (B1, B2), and it moves the carrier, the two designated points and the relation from Supplied to derived; the law stays admitted, as B2. No minimum is claimed: the host does more work here (its `Bool` supplies the two ends), and that is a transfer, not a saving.

## 3. Is the next step forced?

`Forced bill fact := ∀ m, bill m → fact m`. One model of the bill where the fact fails settles it:

```lean
theorem not_forced_of_model (bill fact : M → Prop) (m : M) (hm : bill m) (hf : ¬ fact m) :
    ¬ Forced bill fact
theorem third_not_forced : ¬ Forced beginningBill HasThird
theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge
theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b)
```

The question splits in three.

| Question | Answer | Evidence |
|---|---|---|
| Must something happen next? | No. The present state is a model of its own bill, so no fact that fails in it is forced. A third place and a second edge are not forced at the beginning. A law of succession on the bill would change this, and it would be the admission (B8); none is derived. | `not_forced_of_model`, `third_not_forced`, `second_edge_not_forced`, `bill_leaves_open` (DER-333); Genesis `genesis_underivable`, `underivable_of_empty`; `collapsed_pair_needs_external_policy_or_supply`, `closure_fixpoint_no_unresolved_demand` (TFQ-0451); audit file 4: demand, schedule, carrier growth, price ledger and tie selection are each supplied from outside the state |
| If a demand is admitted and an obstruction is live, is a response forced? | A guarded response is available. It is a menu, not a law of motion, and whether it is taken belongs to an admitted schedule. | `obstP_factors`, `obst_conditions_independent` (DER-250); Genesis thinghood Q2: `two_rule` is a response menu |
| If a response is taken, is it unique? | Up to isomorphism at the first separation under the arity cost, yes. Concretely no: two marks tie, and the tie is the exchange of the two ends. | `mu2_unique_general` (DER-07); `first_separation_six_mu1_ties_and_two_mu2_unary_minima` (TFQ-0381) |

**A reading, not registered.** The audit says every unfreezing mechanism comes from outside the state. With no container there is no outside of the whole, so "outside the state" can only mean another occurrence. A step is then not something the whole does. It is one more occurrence, with what already exists at its source end. Step 36 gives the formal part: a step that only adds is one-way and has no loop, and it carries an injective copy of the beginning (`step_oneway`, `step_carries_beginning`, DER-333). So the honest shape of the story is: admit, take every forced consequence, admit again. It is not a chain of forced moves.

Open, unchanged: whether a wider grammar has a source of demand from inside (OWE-07, OWE-13; Genesis OB-1, S6.6, S9 last bullet).

## 4. The first 50 steps

Step 0, not counted: H, the host.

### Rung 1. Something occurs

| # | Status | Step | Rests on |
|---|---|---|---|
| 1 | ADMIT B1 | One occurrence: a token. With none, a difference can be stated and nothing is witnessed. | `ne_statable_without_events` (DER-86); OWE-02 |

### Rung 2. Its two ends are not glued

Layer: formal distinction; step 10 is a structural obstruction.

| # | Status | Step | Rests on |
|---|---|---|---|
| 2 | ADMIT B2 | The occurrence has two ends and they are not glued. Glued, it is a loop on one point. | `instance_without_law_allows_singleton`, `law_without_instance_allows_singleton` (DER-45); `local_pair_does_not_force_irrefl` (DER-01); OWE-02 |
| 3 | FORCED | Two points, and they differ. One point cannot carry it. | `ne_forced`, `oneOcc_ne` (DER-333); `irrefl_witness_ne`, `no_witness_on_subsingleton` (DER-103); `endpoints_apart`, `no_cut_on_subsingleton` (DER-45) |
| 4 | FORCED | The places are exactly the ends. No place exists apart from the occurrence. | `own_ends_supported`, `ofEnds_onto_iff_supported` (DER-333) |
| 5 | FORCED | The relation is derived: it holds from the one end to the other and nowhere else. | `oneOcc_edge_iff` (DER-333); `initial_edge_iff` (DER-102); `edge_least` (DER-331) |
| 6 | FORCED | Nothing is related to itself, which is the same as "related things differ". | `oneOcc_bill` (DER-333); `quiver_irrefl_iff`, `own_ends_noloop` (DER-331); `irrefl_iff_soundness` (DER-01) |
| 7 | FORCED | One-way: from a to b and not back. Which end is named first is the telling's choice; the reverse is the same object with the names swapped. | `own_ends_asymm` (DER-333); `own_ends_a_o`, `direction_not_recovered` (DER-331); `d2_not_symm` (DER-103); `minimum_has_two_orientations` (DER-45) |
| 8 | FORCED | It is the beginning in an exact sense: it maps in exactly one way into every pointed witnessed relation, and whatever else does so has two points and one edge. With a second occurrence this fails. | `oneOcc_initial`, `oneOcc_iso_d2`, `twoOcc_not_initial` (DER-333); `d2_initial`, `initial_carrier_bool` (DER-102) |
| 9 | FORCED | It sits inside every later difference: its one map into any irreflexive pointed relation is injective. | `beginning_embeds` (DER-333); `d2_map_injective` (DER-102) |
| 10 | FORCED | Gluing the ends makes a loop. A loop survives every replacement and every addition; only removal restores. | `merge_makes_loop`, `collapse_not_rehousing` (DER-333); `image_loop_iff`, `loop_survives_replacement`, `loop_survives_additions`, `only_removal_restores` (DER-87) |
| 11 | FORCED | The law of step 2 is the only sound kind: among two-variable Horn clause sets, soundness transfers exactly when the set has a falsum-headed clause, which is exactly when it entails irreflexivity. | `transfers_iff_has_falsum`, `transfers_iff_entails_irrefl` (DER-112) |
| 12 | FORCED | It can be read: irreflexive is the same as "some readout could witness it". Nothing says a readout operated. | `irrefl_iff_possibly_witnessed` (DER-86) |
| 13 | PRICED | Nine readings of this one difference: 17 implications, 51 countermodels, 4 undecided cells. Each of the four is equivalent to Boolean comprehension (excluded middle plus unique choice into `Bool`). | DER-103; OWE-44; `cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff` (WirPrimitiveChecks) |

### Rung 3. Both ways, and the exchange

Layer: formal distinction.

| # | Status | Step | Rests on |
|---|---|---|---|
| 14 | TIE | Stay one-way, or relate both ways. On two points three relations are irreflexive and inhabited: D2, its reverse, S2. Which one is initial depends on what maps must preserve: edges gives D2; non-edges, over irreflexive objects, gives S2; points alone leaves both. | `minimum_has_two_orientations` (DER-45); `bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction` (DER-56, OWE-05); `s2_not_initial` (DER-102); Genesis S9.2 `initial_P_E_iff`, `S2_initial_P_NE_irrefl` (Genesis `research/s9_obligations`; not in omega_codex at main `b163f83`); Genesis thinghood: two minimum classes |
| 15 | ADMIT B3 | Both ways: the pair is related in both directions (S2). The one-way pair is the countermodel. | OWE-03 (S2); `d2_not_symm`, `s2_symm` (DER-103); `second_edge_not_forced`, `bill_leaves_open` (DER-333) |
| 16 | FORCED | Exactly one symmetry appears: the exchange of the two ends. D2 has none; S2 has the identity and the flip; each end has exactly one counterpart. The exchange comes from the pair, not the pair from the exchange. | `D2_automorphism_trivial`, `S2_automorphism_iff` (DER-02); `counterpart_unique` (DER-01); `character_laws_do_not_force_nontrivial` (DER-330) |
| 17 | FORCED | No side is privileged from inside: no participant is fixed by the exchange, no invariant unary test separates the two, no oriented edge is invariant. | `no_swap_fixed_participant`, `no_invariant_unary_separator` (DER-01); `no_swap_fixed_offdiag_pair`, `equivariant_witness_is_S2Bool` (DER-03); `no_invariant_oriented_edge` (TFQ-0540) |
| 18 | FORCED | In it, with no outside: procedures that only observe give the same outputs on both sides; only a query indexed by an outside referent tells them apart. | `observation_only_outputs_agree`, `mirror_non_identification`, `different_identity_answers` (DER-04) |
| 19 | ADMIT B4 | Composition: two exchanges in a row count as one operation. The catalog charges it although the host supplies it. | OWE-03 (S3) |
| 20 | FORCED | The exchange twice is nothing. The two-element group acts on the two ends freely and transitively, so displacement is defined and position is not. | `c2Mul_self_inv`, `c2Act_free`, `c2Act_transitive`, `c2Displacement_unique`, `c2Displacement_swap_invariant` (DER-02) |
| 21 | FORCED | The exchange has exactly two characters, trivial and sign. A label relative to the other end needs a basepoint. | `character_classification`, `relative_label_unique_after_basepoint` (DER-330) |

### Rung 4. A readout: the observer inside

Layer: formal distinction, with two logical prices.

| # | Status | Step | Rests on |
|---|---|---|---|
| 22 | ADMIT B5 | A register with at least two values, and a readout into it. A constant readout witnesses nothing, and no criterion is uniform over readouts. The price is a second "two". | `constant_readout_witnesses_nothing`, `no_readout_uniform_criterion` (DER-86) |
| 23 | FORCED | A readout sees classes, never the carrier: its kernel is an equivalence, "nonzero" is irreflexive and symmetric, and the readout factors through the classes. | `zeroRel_equivalence`, `nonzero_irrefl`, `nonzero_symm`, `classOf_eq_iff_zeroRel` (DER-05) |
| 24 | FORCED | The readout loses direction: the event is one-way, the apartness it reads is symmetric. | `orientation_lost_in_readout`, `oriented_not_a_readout` (DER-86) |
| 25 | PRICED | For all observers at once: cotransitivity is weak excluded middle, stability is double-negation elimination, locatedness gives weak excluded middle. At one decidable observer they hold outright. | `cotrans_schema_iff_wlem`, `stability_schema_iff_dne`, `located_schema_implies_wlem`, `located_of_decidable` (DER-90) |
| 26 | FORCED | One bit separates one pair and not a triangle, and two bit cuts need not be comparable. | `pair_has_separating_boolean_coarsening`, `triangle_needs_three`, `bit_cuts_incomparable` (DER-86) |
| 27 | FORCED | Read as a bit, the difference computes parity and constants only; "and" is outside it. One admitted NAND would give every finite truth function; it is not on this bill. | `primitive_difference_two_slot`, `xorForm_affine`, `and_not_xor_expressible`, `nand_complete` (DER-183) |
| 28 | FORCED | Two observers: the join of their kernels is the finest common coarsening, and they share a non-constant invariant exactly when that join is not everything. | `join_is_least_upper_bound`, `nonconstant_common_iff_join_not_total` (DER-158) |

### Rung 5. That it happened, and is kept

Layer: formal distinction. Step 29 marks where the fourth layer, performed witnessing, would enter; no step reaches it.

| # | Status | Step | Rests on |
|---|---|---|---|
| 29 | ADMIT B6 | The event: that this occurrence happened and the readout operated on it. It cannot be decoded from the readout and the witnessed relation. | `occurrence_not_decodable_from_W_Q`, `possible_not_witnessed`, `occurred_not_witnessed`, `readout_only_run_records_nothing` (DER-86) |
| 30 | ADMIT B7 | Retention: a store that keeps a record. An absorbing step is stable and retains nothing. | OWE-03 (S4); `absorbing_stable_retains_nothing` (DER-86) |
| 31 | FORCED | What is kept: the record, because nothing deletes; a receipt of the readout in force at the event; present separation only under a guard. | `log_mem_persists`, `witnessedAt_persists`, `observable_retained_under_reread_iff`, `record_persists_observable_lost` (DER-86) |
| 32 | TIE | The same token arrives again: refuse without trace, refuse and count it, or take it in with or without a tag. The modes differ in state and in carrier; nothing on the bill selects one. | `silent_eq_metaMarker`, `fact_state_changes_on_dup`, `reifyUntagged_grows_carrier_on_dup`, `tag_separates_reified_modes` (DER-09) |

### Rung 6. Succession

Layer: operational specification (replay) and structural obstruction (no return).

| # | Status | Step | Rests on |
|---|---|---|---|
| 33 | FORCED | Nothing so far yields a successor. A static relation fixes no update; a collapsed pair needs an outside policy or supply; closure ends at a fixpoint with no demand left. | `static_relation_does_not_force_refusal` (DER-01); `collapsed_pair_needs_external_policy_or_supply`, `closure_fixpoint_no_unresolved_demand` (TFQ-0451); `third_not_forced` (DER-333); Genesis `genesis_underivable`, `supply_no_op`; audit files 2 and 4 |
| 34 | ADMIT B8 | A step and a history: before and after, kept in order. The empty transition relation is the countermodel. "There wasn't a mark, there is a mark" needs two states, an ordered pair, retention and a predicate. | OWE-04 (M3); audit file 2, section 2.2 |
| 35 | FORCED | A history replays, and replay commutes with appending. | `accepted_replay_has_typed_history`, `replay_commutes` (DER-32) |
| 36 | FORCED | The arrow needs no clock: a step that only adds cannot return; succession is irreflexive and asymmetric. A step is again a one-way difference, now between states, and it carries a copy of the beginning. | `strict_measure_irrefl`, `strict_measure_asymm`, `strict_measure_no_return` (DER-18); `applyDelta4_cycle_eq`, `no_encoded_two_cycle` (DER-93); `immediateSuccession_irrefl_of_m3`, `immediateSuccession_asymm_of_m3` (TFQ-0550); `step_oneway`, `step_carries_beginning` (DER-333) |
| 37 | FORCED | Two cannot make three alone: on two states every self-driven orbit repeats by its second step, and a fixed point shows a constant. | `two_state_autonomous_orbit_exhausted_by_step_two`, `internal_fixed_point_cannot_acquire_witness` (DER-56) |

### Rung 7. Questions and a demand

Layer: formal distinction (gates) and operational specification (the guarded step).

| # | Status | Step | Rests on |
|---|---|---|---|
| 38 | ADMIT B9 | A family of contexts: questions with a hole. With none, no distinct pair is separated. | OWE-04 (M2); `empty_tuple_separates_no_distinct_pair` (DER-46) |
| 39 | FORCED | A collapsed pair is separated by one new item exactly when that item is an instance mentioning one of the two. | `uncollapse_item_iff_new_mention` (DER-124); `one_instance_separates_iff_touches` (DER-46) |
| 40 | ADMIT B10 | A demand: this pair is to be kept apart. Requirements grow only at a successful `require`. | `reqs_cannot_grow_without_require`, `replay_reqs_iff_successful_require` (DER-92) |
| 41 | FORCED | An obstruction is live only when four independent gates all hold: retained, protected, observation declared, observer reads zero. Then a guarded step is available. It is a menu at an obstruction, not a law of motion. | `obstP_factors`, `obst_conditions_independent` (DER-250); Genesis thinghood, Q2 |

### Rung 8. Cost

Layer: structural obstruction.

| # | Status | Step | Rests on |
|---|---|---|---|
| 42 | ADMIT B11 | An additive cost: numbers that add up. The ledger needs a host of its own. | OWE-03 (S5); audit file 4, question 5 |
| 43 | TIE | The first separation costs two. At cost two there are six ties; with the arity cost two concrete marks remain, and they are isomorphic. The tie that survives is the exchange of step 16. | `cost1_insufficient_general`, `mu2_unique_general` (DER-07); `first_separation_cost_two_floor`, `first_separation_six_mu1_ties_and_two_mu2_unary_minima` (TFQ-0381); `raw_item_cost_ties` (DER-45) |
| 44 | FORCED | Refinement is bounded: each strict refinement raises the class count, and the count cannot pass the number of items. | `quotient_refinement_bound` (DER-08); `regime4_strict_class_count_growth` (DER-24) |

### Rung 9. A third

Layer: structural obstruction.

| # | Status | Step | Rests on |
|---|---|---|---|
| 45 | ADMIT B12 | A third place. Two do not give it (step 37). Pairs of pairs give three classes instead, which is a different admission. | OWE-04 (M1); `pairToFin3_surjective` (DER-29); OWE-06 |
| 46 | FORCED | On three places every exchange fixes one. A single equivariant choice falls on the fixed place; an offer of two keeps the orbit. | `no_free_three_involution`, `three_involution_has_fixed_point` (DER-330); `swap3_deterministic_vs_multi_offer` (DER-03) |
| 47 | FORCED | No natural frame: a natural section exists exactly when there is a fixed admissible pair. Choosing is possible, choosing naturally is not; a twisted triangle is solvable pairwise and not as a whole. | `natural_section_exists_iff_fixed_pair`, `selection_is_possible_naturality_is_not`, `twisted_triangle_pairwise_solvable_no_global` (DER-15) |
| 48 | FORCED | Reports glue in at most one way, and agreement on overlaps does not give a whole. | `sheaf_iff_existence_and_separated`, `glued_report_unique`, `equality_constraint_countermodel_no_global` (DER-43) |

### Rung 10. Differences that add up, and the edge

Layer: structural obstruction.

| # | Status | Step | Rests on |
|---|---|---|---|
| 49 | FORCED | With signs, the boundary of a boundary is zero in every dimension; without signs it is not. On a loop every local check can pass while the loop sum does not: locally green, globally red, with a sharp bound. On the triangle, closed is exact and the least repair cost meets a dual witness. | `d2_zero_unrestricted`, `signless_countermodel` (DER-91); `holonomy_bound`, `local_green_global_red` (DER-121); `triangle_int_exact_iff`, `triangle_l1_strong_duality_attained` (DER-30) |
| 50 | FORCED, then OPEN | No evaluator inside represents its own diagonal; against any finite list of codes there is a behaviour none reproduces. The whole is never one of its parts. Open from here: a source of demand from inside. | `diagonal_non_exhaustion`, `tower_persists` (DER-17); `no_onto_family` (DER-108); OWE-07, OWE-13; Genesis OB-1, S6.6 |

Beyond step 50 the DAG has curvature as the failure of `d1 d0 = 0` (DER-120), plaquette holonomy (DER-197), relative holonomy (DER-195), the computation layer (DER-182 to DER-194), and ten IMAGINED nodes (IMG-01 to IMG-10: higher cochains, observer functor and causal diamonds, the L1 to L2 bridge, finite quantum mechanics, gauge sectors, Regge gravity, constructor theory, self-hosting). None of the IMAGINED nodes is derived.

## 5. The bill after step 50

| Line | Step | Admission | DAG catalog |
|---|---|---|---|
| H | 0 | host | S0, OWE-01 |
| B1 | 1 | one occurrence | S1, OWE-02 (part) |
| B2 | 2 | its two ends unglued | S1, OWE-02 (part) |
| B3 | 15 | both ways | S2, OWE-03 |
| B4 | 19 | composition | S3, OWE-03 |
| B5 | 22 | register and readout | none: DER-86 names it, the catalog has no tag |
| B6 | 29 | the event | none: DER-86 `Occurred`, no tag |
| B7 | 30 | retention | S4, OWE-03 |
| B8 | 34 | step and history | M3, OWE-04 |
| B9 | 38 | contexts | M2, OWE-04 |
| B10 | 40 | demand | none: DER-92 `require`, no tag |
| B11 | 42 | additive cost | S5, OWE-03 |
| B12 | 45 | a third | M1, OWE-04 |

Counts over steps 1 to 50: ADMIT 12, FORCED 33, TIE 3 (steps 14, 32, 43), PRICED 2 (steps 13, 25).

"At least for now", line by line:

| Line | Is there a known route to discharge it? |
|---|---|
| H | No. Step 50 and audit file 4 both say the regress does not close from inside. IMG-10 would internalise stages, not remove the host |
| B1 | No. An empty supply admits nothing |
| B2 | No. "Two" has no derivation on record; Genesis withdrew the one it had |
| B3 | A tie, not a debt: it can be declined (stay with D2) |
| B5, B6 | B6 is outside formal reach by its nature. B5 is what an observer is |
| B8, B10 | Open: OWE-07, OWE-13, Genesis OB-1. This is the live question of the programme |
| B12 | Narrowed, not discharged: OWE-06 (three from pairs needs pair formation) |
| B4, B7, B9, B11 | No route recorded |

## 6. What is registered and what is cited

Registered as DER-333, in `lean4/WitnessedDifference/Beginning.lean`:

| Claim | Theorems |
|---|---|
| An unoccupied place is related to nothing; places are the glued ends exactly under support; support can fail | `unoccupied_unrelated`, `related_are_ends`, `isEnd_iff_glue`, `supported_iff_glue_onto`, `ofEnds_injective`, `ofEnds_onto_iff_supported`, `support_can_fail` |
| Injective re-housing changes no relational fact; merging two ends makes a loop | `rehouse_rel`, `rehouse_irrefl`, `rehouse_outside`, `rehouse_supported_iff`, `merge_makes_loop`, `collapse_not_rehousing` |
| One occurrence with unglued ends is initial and is `d2` in another housing; two occurrences are not initial | `own_ends_glue_id`, `own_ends_supported`, `own_ends_asymm`, `oneOcc_initial`, `oneOcc_ne`, `oneOcc_edge_iff`, `oneOcc_iso_d2`, `twoOccA_ne_twoOccB`, `twoOcc_not_initial` |
| "Forced" as a definition, what the bill forces and what it leaves open both ways | `not_forced_of_model`, `oneOcc_bill`, `oneOcc_no_third`, `oneOcc_no_second_edge`, `ne_forced`, `third_not_forced`, `second_edge_not_forced`, `bill_leaves_open`, `beginning_embeds` |
| A step that strictly raises a count is one-way and carries the beginning; the hypothesis is satisfiable and its strictness is used | `step_oneway`, `step_carries_beginning`, `succ_step_raises`, `loop_step_not_oneway` |

These are short. The initiality statement is DER-102's in another housing: `oneOcc_iso_d2` states the bijection of `Unit × Bool` with `Bool` as an isomorphism of pointed relations, and `oneOcc_initial` is checked directly by the same argument as `d2_initial` (DER-102). `step_oneway` restates DER-18's content for a bare count. What the node adds is the support rule, the re-housing rule, the two-sided statements about the bill, and the link: the occurrence-first floor, pointed initiality and the no-return law are one object seen three times.

Not claimed by the node: a minimum (no comparison class or cost measure is fixed under which the bill is least); a derivation of two-ness; an occurrence from inside; an operational specification or a performed witnessing; that a step exists or must happen.

Everything else in section 4 is cited from main or from Genesis, and is not re-derived. One caution on tags: the DAG lists admissions per node, not per theorem. Where a theorem is cited before a tag of its node is on the bill (DER-86 at steps 1, 12, 22 to 26; DER-03 at step 17; DER-05 at step 23; DER-45 at steps 2, 3, 14; DER-56 at step 14; DER-124 at step 39), the theorem cited does not use the later admission.

## 7. Open in this note

1. **The tie at step 14.** Decided on 2026-11-11 as a choice of telling: the spine follows the DAG, one-way first, both ways admitted at step 15. The tie itself stands: under maps that preserve non-edges the symmetric pair is the initial one instead. The Genesis S9.2 result that settles which class of maps gives which was not in omega_codex at main `b163f83`.
2. **The order of rungs 4 to 9** is one linear reading of a partial order. B5 needs only B1 and B2; B9, B11 and B12 do not need one another. The order here is the telling's.
3. **Whether the event (B6) can be more than a line on the bill.** DER-86 lists it as open what makes an `Occurred` proof evidence of an event and not a description of one.
4. **Whether any formulation removes "two" from the host.** None was found, and no obstruction theorem was found either.
5. **The reading in section 3** (a step is one more occurrence) is a proposal. It fits steps 9 and 36; it is not a derivation of dynamics.

## 8. Owed

1. Catalog entries for the three admissions that have no tag (B5, B6, B10). A catalog change is its own slice.
2. Genesis S9.2 morphism classes into omega_codex, for step 14.
3. A per-theorem admission tag where a node's tag is coarser than the theorem cited (list in section 6).
4. The statements of section 3 over quivers with the unglued-ends condition, where the node states them over pointed relations.
5. Steps 51 onward: curvature, holonomy, computation, and what each IMAGINED node would have to admit.
