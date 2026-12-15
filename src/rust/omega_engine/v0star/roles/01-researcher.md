# researcher/math expert

Spawned subagent `01a2778e-e789-7ca3-87c6-6569a42a8232` (`math-proof-worker`) on the current crate. Exit 0. It read `src/signed.rs`, `src/experiments.rs`, `lean/V0StarSign.lean`, and `ACCOUNT.md`. It did not run Lean or cargo.

1. **Accept.** The obstruction is the GF(2) fundamental-cycle syndrome. `euler_cycle_rank` is separate. `merge_euler_with_syndrome` refuses the alias. Even triangle: Lean `triangle_cycle_rank` is 1 and `even_triangle_class_vanishes` is syndrome weight 0.
2. **Accept.** `gauge_vertex` preserves the triangle sum (`gauge_preserves_triangle`). `heal_once` is the lift stored by `square_grid`: the protected sign and the cycle rank stay, the floor drops, and the obstruction id changes.
3. **Accept.** `square_grid` is two levels with two cells. No 420-slot table and no object named `One`. One does not imply Lift, Forget, Refuse, or the grid.
4. **Accept.** `identity_from_basis` sets `Phi.residual` to 1. `Separation.epsilon` is the Hamming weight of the sign vectors. Neither is H¹.
5. **Accept.** `large_group_generator_average` returns `NotBurnside` and no orbit count.
6. **Reject the citation, not the statement.** `discover` does call both constructors. `repetition_as_law` always returns `RepetitionIsNotALaw`. `apply_generator` calls `clear_unprotected_odd_cycles`. This pass was not given `tests/v0star_contract.rs`, so it did not see `crystallization_beats_brute_and_repetition_is_not_a_law`. That test is in the crate and asserts `apply_generator.ops < brute_clear.ops`.

RESEARCHER: REJECT on item 6's missing test file only. The other five items are accepted.
