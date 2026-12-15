# /woland

Spawned subagent `01a27782-4334-7031-b430-e2ae5d8c4e46` (`pr-review-toolkit:code-reviewer`), after the researcher, the opposer, the developer, and the code reviewer. Exit 0. This pass read the tree after the post-review edits. It did not vote. Each close cites the current source.

The four passes on the current crate were separate spawned agents. The second close below is the last disposition.

## Closes

1. **Accept.** `merge_euler_with_syndrome` returns `ConstructionsDisagree` on the even triangle (Euler rank 1, syndrome weight 0) and `RankIsNotTheSyndrome` on the odd triangle (rank 1, weight 1). That function has no `Ok` path. `retrospective_merge` on the bowtie returns `Ok` for a different comparison: the odd bit and the cycle rank agree. The receipt names both. Test: `retrospective_merge_requires_values_and_refuses_euler_alias`.
2. **Accept.** A gauge is not the lift. `gauge_preserves_the_class_and_is_not_the_lift` keeps `class_delta = 0` while `heal_once` changes the obstruction id. An isolated vertex is a counterexample: `gauge_vertex` flips nothing, so `Separation.epsilon` is 0, and `Separation::label` refuses.
3. **Accept.** The shipped tower is the 2×2 bowtie grid from `square_grid`. There is no 420-slot table and no object named `One`. The grid does not scan every edge. Test: `square_grid_is_monotone_and_separated_by_lifts` calls `admit_lambda` on edge 0 of the healed bottom cell and gets `IncreasesPhi`.
4. **Accept.** `Phi.residual` is the constant 1. `Separation.epsilon` is the Hamming distance of the sign vectors. Neither is `h1_dimension`. Test: `representative_entry_is_stable` (both labels start with `0+` and are not equal).
5. **Accept.** `large_group_generator_average` returns `NotBurnside` and does not compute a fixed-point average or an orbit count. `symmetry_cut` returns `BadGraph("no cycle to cut")` when `h1_dimension == 0`. Test: `symmetry_cut_and_burnside_refusal`.
6. **Accept.** `VerifiedGenerator` is minted only by `discover`, which calls both constructors. A public `compared_values` flag is not that proof. `repetition_as_law` returns `RepetitionIsNotALaw`. `investigate(None)` is `brute_clear` alone. Test: `crystallization_beats_brute_and_repetition_is_not_a_law` (`apply_generator.ops < brute_clear.ops`).
7. **Accept.** The obstruction id is the fundamental-cycle syndrome from `identify`. Nothing in `signed.rs` or `experiments.rs` reads a 28-bin bigram matrix. The bowtie heal changes the syndrome while `tests/hist_fixture/sbe.rs` is not an input.
8. **Accept.** `AUTHORITY_EFFECT` in `src/lib.rs` is `None`. `representative_json` interpolates that constant. The proof is the constant and `authority_effect_is_none`, not the Python observer.
9. **Accept.** `vanished_class_as_h1_zero` returns `VanishedClassIsNotH1Zero` only when the class is zero and the rank is positive. Otherwise it returns the ordinary identity. Test: `erased_distinction_and_vanished_class_fail_closed`.
10. **Accept.** `IncreasesPhi` is an unprotected flip that raised Φ. A sign change that does not raise Φ is `ErasedDistinction`. If nothing lowered the floor and nothing raised Φ, the result is `BadGraph("no move lowers the floor")`. Test: `heal_once` on the odd triangle protected as itself is `ErasedDistinction`.
11. **Accept.** `simple_cycle_signs` shifts by `vertex % 64`. The 65-vertex one-edge graph returns `Err` rather than panicking.
12. **Accept.** The duplicate column is `duplicate_extras` only. `macro_rules` is a separate row. Test: `measurement_counts_a_duplicate_file_and_lists_every_row`.

The opposer’s isolated-vertex objection is kept: epsilon 0 is not a separation. The opposer’s rejection of `compared_values` as proof is kept: only `discover` mints a generator. The opposer’s rejection of the full power-set denominator is kept: `brute_clear` stops at the first clearing mask, and the held-out comparison is `apply_generator` against that search (68 ops against 330 on the recorded run). The code reviewer’s empty-certificate cut and the `n ≥ 64` panic are closed by `symmetry_cut_and_burnside_refusal`.

The White Barn compression is accepted. Perception is `identify`. Healing is `heal_once`. The verdict is a `Refuse` variant, and nothing is authorized. The trace is `Option<&VerifiedGenerator>`. Crystallization is `clear_unprotected_odd_cycles` after `discover`. One does not imply Lift, Forget, Refuse, or the Tower.

## Second close

Spawned subagent `01a27794-5c68-7e53-9c7e-31e3d6fcc324` after the four passes on the current crate. Exit 0. It closed the two objections those passes left open. The code stays.

**Accept, retained.** The bowtie test checks one inverse edge. `square_grid` does not scan every edge. On a graph whose first lowering edge is not index 0, `admit_lambda(..., 0)` can return `ErasedDistinction`. That limit is the claim. Test: `square_grid_is_monotone_and_separated_by_lifts`.

**Accept, retained.** A protected list shorter than 3 is `BadGraph("cycle shorter than 3")` from `identify`, before `vanished_class_as_h1_zero` looks at the class. That error is not a report of H¹ = 0. `VanishedClassIsNotH1Zero` is returned only after `identify` succeeds and only when the class is zero and the rank is positive. The odd triangle returns the identity. Test: `erased_distinction_and_vanished_class_fail_closed`.

DISPOSITION: ACCEPT
