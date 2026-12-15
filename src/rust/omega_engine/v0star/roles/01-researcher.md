# researcher/math expert

Spawned subagent `01a2776b-f224-7233-8544-b9ecd7fc6fb5` (`math-proof-worker`). Exit 0. The pass read `src/signed.rs`, `src/experiments.rs`, `tests/v0star_contract.rs`, and `lean/V0StarSign.lean`. It did not execute code and did not claim a Lean run.

## Accept

1. The obstruction is the GF(2) fundamental-cycle syndrome together with its length, not Euler's cycle rank. Even triangle: rank `3 - 3 + 1 = 1`, syndrome `0`. `merge_euler_with_syndrome` returns `ConstructionsDisagree` because `1 ≠ 0`. If the integers had agreed it would still return a refusal, never `Ok`.
2. A vertex gauge preserves every cycle sum. `class_delta = 0` and `epsilon` is the Hamming weight of the sign vectors. The vertical step is `heal_once`. On the bowtie the odd triangle's syndrome bit flips and the protected sum stays 0. Lean `gauge_preserves_triangle` is Bool case analysis on the triangle, not a formalization of the grid.
3. `square_grid` is two levels, two cells each. `Separation::label` is `0+ε` only when `class_delta = 0` and `epsilon > 0`. There is no 420-slot table and no object named `One`. Success is partial: `sibling_gauge` refuses when no non-identity vertex gauge preserves the syndrome.
4. The four quantities stay separate: `Phi.floor`, constant `Phi.residual = 1`, `h1_dimension`, and `Separation.epsilon`. Even triangle: class zero and rank 1. A single edge has rank 0. `0+1` after a lift and `0+ε` on a level are different strings.
5. `large_group_generator_average` returns `NotBurnside` and no orbit, for `symmetry_order > 5000` and for every smaller order. `triangle_rotation_burnside` lists the full rotation group of order 3. The hand count is `(8+2+2)/3 = 4`, matching the four orbits. The test checks `orbits == enumerated`, not a hardcoded 4.
6. On the shipped fixtures, `discover` accepts the spanning-tree construction and the simple-cycle construction only when the names differ and the compared fields agree. `repetition_as_law` ignores its count. Held-out reuse being cheaper was, at the time of this pass, a fixture fact about a full `2^k` scan, not a theorem for every graph.

## Naming fault

`construction_simple` writes Euler's rank into a field named `h1_dimension`. The merge compares that rank with the basis length, not a count of simple cycles.

## White Barn

Perceive is `identify`. Heal is `heal_once`. The verdict is a `Refuse` variant. The trace is `Option<VerifiedGenerator>`, and `None` carries nothing. Crystallization is applying the generator on a held-out graph. Refused: an SBE bigram density matrix as cohomology, motif frequency or a repetition count as a law, a Meta-10–20 tower beyond the 2×2 grid, and a character retinue. `authority_effect` is `None`.

## What this pass saw that later edits changed

This pass read `vanished_class_as_h1_zero` when both arms returned the same error, and it read `investigate(None)` as a full subset scan. Those two shapes were replaced before the final disposition. The separation of the syndrome from the rank, the gauge from the lift, and the large-group refusal were not withdrawn.
