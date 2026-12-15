# opposer of the researcher

Spawned subagent `01a2776b-f224-7233-8544-b9faca95d5e3` (`math-proof-worker`). Exit 0. The pass read `src/signed.rs`, `src/experiments.rs`, `src/measure.rs`, `tests/v0star_contract.rs`, and `observe/observe_signed_graph.py`. It did not execute them. It quoted the old `vanished_class_as_h1_zero`, which returned `VanishedClassIsNotH1Zero` on both arms.

## Closes

1. **Keep** the `heal_once` Ok-path: the obstruction id changes, the protected sign and `h1_dimension` stay, and the floor drops. **Reject** `IncreasesPhi` as the name of "Φ went up," because the old else-branch used it whenever no move lowered the floor.
2. **Reject** "every gauge is a horizontal lambda with epsilon > 0." An isolated vertex has epsilon 0. A degree-1 gauge flips a bridge and is not a lift. **Keep** only cycle-sum invariance, and require a sign change before calling a gauge a separation.
3. **Reject** "the 2×2 grid never admits an increasing lambda" as a universal scan. `square_grid` checks the four stored cells. The contract calls `admit_lambda` once, on edge 0 of the bottom-left cell, which is the inverse of the first lift.
4. **Reject** the old `vanished_class_as_h1_zero`. Both arms were the same error, so the premise was dead. The even-triangle test does not exercise an odd triangle.
5. **Keep** `large_group_generator_average`. No numeric orbit and no executable average. Do not grow a formula under that name.
6. **Reject** `compared_values` as proof a comparison occurred. `Construction` is a public struct a caller can fill in. **Keep** only the even-triangle refusal `1 ≠ 0`. When the integers match, `merge_euler_with_syndrome` still does not return `Ok`.
7. **Keep** `prior: None` as an information channel. **Reject** the old full power-set cost: `brute_clear` kept scoring masks after `found` was set. That is a padded denominator, not the uncrystallized investigation.
8. **Reject** the old Python observer. It folded the literals `(1,1,1)` and `(0,0,0)` and did not walk an edge list it owned. The JSON wrote `authority_effect` as the characters `null`.
9. **Reject** `Phi.residual` as ε. Residual is the constant 1. **Keep** `Separation { class_delta: 0, epsilon: hamming }` under a label that is not `floor+residual`. On the bowtie gauge, epsilon is 2 or 4, not 1.
10. **Reject** the observer's hardcoded null as evidence that `AuthorityEffect` is `None`. The constant lives in `lib.rs`, which this pass was not assigned.

No close in this list is a vote. Each one is a reading of the source or a counterexample (isolated vertex, forgeable `compared_values`, full mask loop).
