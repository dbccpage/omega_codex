# Omega Engine V0*

V0* is the executable residue of the White Barn pipeline and of the UROS ascent grid. It is one crate, `src/omega_engine_v0`, package and binary `_v0`. AuthorityEffect is None. It does not restore the Meta-10–20 tower, the 420-slot lambda table, or the character retinue.

## What is computed

A finite undirected graph carries an edge sign in {0, 1}. The cycle space over GF(2) has dimension |E| − |V| + c. A spanning tree produces one fundamental cycle per extra edge. The sign syndrome is the parity of each of those cycles. That syndrome is the obstruction identity.

Two facts are kept apart.

- [σ] = 0 means every fundamental cycle is even. The signing is a coboundary.
- H¹(G; ℤ₂) = 0 means there are no cycles. The dimension is the cycle rank.

An even triangle has syndrome 0 and rank 1. Reporting that vanished class as H¹ = 0 is refused (`VanishedClassIsNotH1Zero`). A single edge has rank 0. Those are different graphs.

Φ is a pair, not a cohomology group. `floor` is the number of odd basis cycles that are not the protected cycle. `residual` is 1 while that protected cycle is still reported. The string `0+1` means the unprotected floor is gone and the distinction is still there. It is not the equation H¹ = 0 + ε, and ε is not a scalar standing in for the group.

On one level, two lambdas are a signing and a vertex gauge of that signing. A gauge flips both ends of each incident edge, so every cycle sum is unchanged (`class_delta = 0`) while the sign vectors differ by a positive Hamming distance ε. Their separation label is `0+ε`. A gauge is not a lift.

A lift flips one unprotected edge that lowers `floor`, leaves the protected sign unchanged, and leaves the cycle rank unchanged. The obstruction identity changes. The grid shipped here is two levels by two lambdas on the bowtie (an odd triangle and an even triangle sharing a vertex). The four stored cells do not raise Φ relative to the first cell on their level. The grid does not try every edge of every cell. `IncreasesPhi` is returned only when a tried flip raised Φ. A protected flip that would lower the floor is `ErasedDistinction`. If no flip lowers the floor and none raised Φ, the refusal is `BadGraph`.

The same repair, once the spanning-tree syndrome and the simple-cycle search agree inside `discover` on two training graphs, is a verified generator. On a held-out graph it flips the least edge of each unprotected odd basis cycle and confirms the result. That operation count is strictly below the uncrystallized path, which stops at the first clearing mask and does not score the rest of the power set. The simple-cycle search is not added on top of that mask search. A public `compared_values` flag is not that comparison. Repeating a success is not a law. A shared file name is not a shared construction. Euler's rank is not the syndrome, including when the two integers happen to be equal.

A carried `VerifiedGenerator` is the only way one run changes the next. A call with `None` does not read any other result.

The large-group branch of historical `orbit_reduction.rs` (`symmetry_order > 5000`, average of generator fixed points divided by the claimed order) returns `NotBurnside` and no orbit count. Burnside is used only for the full rotation group on 3-bit signings, and only when the average equals an enumeration of the orbits.

## White Barn, compressed

The textbook pipeline was perceive → retinue → Everett → healing → verdict → trace → crystallization. The parts that remain are ordinary functions.

| Act | What remains |
|---|---|
| Perception | `identify` |
| Healing | `heal_once`, and only when Φ does not increase |
| Verdict | the `Refuse` variants; nothing is authorized |
| Trace | `investigate(..., Option<&VerifiedGenerator>)` |
| Crystallization | `discover` then `apply_generator` |

Refused as mathematics of this residue: the 28-bin bigram density matrix (purity of a character Gram matrix is not a sign class); motif counts as laws; the LLM retinue; QUIP unitaries; the Meta stack; preallocated lambda slots.

## Crosswalk

| Historical mechanism | Mathematical structure discovered | Existing owner | New result | Verification |
|---|---|---|---|---|
| `coend_sign` / `magic_gap` frustration / several `betti_1` copies | GF(2) sign syndrome, separate from cycle rank | `_ow/omega_epistemic` `sign.rs` already gauges signs; not linked | `identify` | `obstruction_changes_and_distinction_holds`, `erased_distinction_and_vanished_class_fail_closed` |
| Textbook §6.6 gauge healing | A gauge preserves cycle sums | same epistemic gauge | `gauge_vertex` is horizontal, not the lift | `gauge_preserves_the_class_and_is_not_the_lift`; Lean `gauge_preserves_triangle` |
| Ascent lift between levels | One unprotected odd cycle can be cleared without touching a protected cycle | no linked owner | `heal_once`, `square_grid` | `square_grid_is_monotone_and_separated_by_lifts` |
| `orbit_reduction` large-group branch | Generator-fixed-point average is not Burnside | historical file, unread beyond the branch at lines 529–596 | `large_group_generator_average` | `symmetry_cut_and_burnside_refusal` |
| Cycle-basis versus listing cycles | The syndrome cuts the simple-cycle search on K4 | no linked owner | `symmetry_cut` | same test |
| `habit_crystallizer` hit counter | Repetition proposes nothing; a checked generator can | no linked owner | `discover`, `apply_generator`, `repetition_as_law` | `crystallization_beats_brute_and_repetition_is_not_a_law` |
| Gödel-loop antibody file | A value carried in the caller changes the next cost | no linked owner | `investigate` | `workflow_output_changes_the_next_run_only_when_carried` |
| Euler `betti_1` merged with the sign class by name | Rank and syndrome differ on an even triangle | many historical copies | `merge_euler_with_syndrome` refuses | `retrospective_merge_requires_values_and_refuses_euler_alias` |

## Tower

No Meta tower is justified. The 2×2 grid is the square the user described: levels separated by a lift, lambdas on a level separated by Φ = 0 + ε, and no lambda increases Φ. One does not imply Lift, Forget, Refuse, or this grid. An extensible representation does not defeat Lawvere. The diagonal obstruction for a richer language is open; this crate does not build that language.

## Failed compressions

- Euler rank and the sign syndrome. Even triangle: rank 1, syndrome weight 0. `merge_euler_with_syndrome` returns `ConstructionsDisagree`. Odd triangle: rank 1 and weight 1, and the same function returns `RankIsNotTheSyndrome`. Equal integers are not the identification.
- Calling a gauge the lift. The syndrome is unchanged, so the obstruction identity is unchanged.
- A vanished sign class reported as H¹ = 0. The even triangle keeps a positive rank. `vanished_class_as_h1_zero` returns `VanishedClassIsNotH1Zero` only when the class is zero and the rank is positive. An odd triangle, where that premise is false, returns the ordinary identity.
- `symmetry_order = 5001` scored by generator fixed points. `large_group_generator_average` returns `NotBurnside` and has no orbit field in that variant.
- Two functions merged because both are named `h1` and the values were not compared. `retrospective_merge` returns `NameOnlyMerge`.
- Five repeated successes declared a law. `repetition_as_law` returns `RepetitionIsNotALaw` for every count.
- Flipping a protected edge and calling the distinction preserved. `admit_lambda` returns `ErasedDistinction`.
- A lambda that restores an odd cycle after the floor hit 0. `admit_lambda` returns `IncreasesPhi`.
- The SBE bigram matrix as this obstruction. Two strings can share a purity and induce different triangle signs. The matrix is not read.
- Motif frequency as crystallization. The generator has to clear a held-out graph at a measured lower cost. The count of repeats does not.

## Open questions

- Epistemic renormalization. The defect δ_ab = R_ab(ρ_b) − ρ_a, from the charter, is not identified with Φ or with ε. Whether a channel that contracts δ preserves a declared distinction is open. `_ow/omega_epistemic` is the place that investigation already lives. This crate does not copy it.
- What an extension of the representation permits, in the sense of the Lawvere note. Unread in this pass beyond the charter's question. No termination or minimality claim.
- Whether anything in the unread AutoP compiler or the `.atp` set is still missing from Lean, Aleph IR, or the current operads. Not determined.
- Whether `Phi.residual`, which stays 1 for every successful `identify`, should be replaced by a finer witness than "the protected cycle is still in the report." The horizontal 0+ε separation is the Hamming distance and is independent of that flag.

## Unread

Not read, and not used as evidence: the AutoP grammar and the `.atp` corpus; the 1,333-file algebraic ascent; textbook parts VII–IX and the later JSONL catalog; `unified_trace_system.md`; the motif, geodesic, ring-3, and Everett-branching textbooks; the SBE demo script (not run); the body of `004_the_tower.md` past its headings; `ANA000000009` past the charter's instruction to read it; the body of `_ow/omega_epistemic/src/sign.rs` past its header. The 1,204-file rating was not redone. Archive trees were not edited.

`equations.tex` was read through the purity definition. The White Barn textbooks' solve pipeline (§2.1), the ascent directory sketch (§3.2), and gauge healing (§6.6) were read. Charter §§9–18 were read. The historical generator-average branch was read.

## Languages

Rust performs the checks. Python (`observe/observe_signed_graph.py`) XORs the bowtie triangles from its own edge list and compares that to the JSON of `_v0`. Lean (`lean/_V0Sign.lean`) proves, by cases on `Bool`, that a vertex gauge preserves the triangle sum, and that a zero signing is not the same statement as cycle rank 0. Relationships not passed through the Lean log are not counted as verified.
