# opposer of the researcher

Spawned subagent `01a2778e-e789-7ca3-87c6-65740c07f37c` (`math-proof-worker`) on the current crate. Exit 0. It read `src/signed.rs`, `src/experiments.rs`, `tests/v0star_contract.rs`, and `observe/observe_signed_graph.py`. No vote.

1. **Keep.** `heal_once` returns `Ok` only when an unprotected flip drops the floor and leaves the protected sign and `h1_dimension` unchanged. `IncreasesPhi` is the unprotected-increase arm. The empty search is `BadGraph("no move lowers the floor")`. Test: `obstruction_changes_and_distinction_holds`.
2. **Keep.** An isolated vertex is a counterexample to "every gauge is a separation." `gauge_vertex` flips nothing, `epsilon` is 0, and `Separation::label` refuses.
3. **Reject as a universal claim.** `square_grid` does not scan every edge. On the bowtie, `admit_lambda` of edge 0 on the healed bottom cell is `IncreasesPhi` because that edge is the one `heal_once` flipped. On another graph the first lowering edge need not be index 0, and `admit_lambda(..., 0)` can return `ErasedDistinction`. The bowtie assertion is fixture order.
4. **Reject the word "only".** `vanished_class_as_h1_zero` returns `VanishedClassIsNotH1Zero` when the class is zero and the rank is positive, and the odd triangle returns `Ok`. A protected list shorter than 3 fails earlier: `identify` returns `BadGraph("cycle shorter than 3")`. Counterexample: a single edge with vertices `[0, 1]`.
5. **Keep.** `large_group_generator_average` has no numeric orbit. Test: `symmetry_cut_and_burnside_refusal`.
6. **Keep.** `compared_values` is a public field and is not a comparison. Even triangle: `ConstructionsDisagree` (`1 ≠ 0`). Odd triangle: `RankIsNotTheSyndrome`, never `Ok`. Test: `retrospective_merge_requires_values_and_refuses_euler_alias`.
7. **Keep.** `investigate(None)` is `brute_clear` only, and that search stops at the first clearing mask. The crystallization test compares `apply_generator.ops` with `brute_clear.ops`.
8. **Keep.** `cycle_parity` walks the file-local `EDGES` tuple. There is no spanning tree in the Python file.
9. **Keep.** `Phi.residual` is the constant 1. `Separation.epsilon` is a Hamming weight. `representative_entry_is_stable` asserts the two `0+` labels differ.
10. **Keep.** `AUTHORITY_EFFECT` in `src/lib.rs` is `None`. `authority_effect_is_none` asserts that constant. The Python null check only reads the printed JSON.

OPPOSER: DONE
