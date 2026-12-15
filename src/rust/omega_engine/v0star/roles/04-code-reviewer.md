# code reviewer

Spawned subagent `01a2776b-f224-7233-8544-ba1df9eb02a2` (`pr-review-toolkit:code-reviewer`). Exit 0. It reviewed the crate, including `observe/observe_signed_graph.py` and `lean/V0StarSign.lean`, and ran the contract tests. Overall **Reject**. The numbers below are that pass's measurements, not a later re-run.

## Reject

`heal_once` did not use the same class as `admit_lambda`. On an odd triangle protected as itself, `admit_lambda` returns `ErasedDistinction` and `heal_once` returned `BadGraph("no move lowers the floor")`. On a both-even bowtie, an unprotected flip raises the floor, so `heal_once` returned `IncreasesPhi`, while a protected flip changes the sign and does not raise Φ.

`symmetry_cut` compared the sum of fundamental-cycle lengths with the simple-cycle search count. On K4 that was 10 versus 192, while `identify` on the same graph reported basis-search ops 29. On a 4-vertex path the length sum is 0 and the naive walk is 24, so the cut returned `Ok` for an empty certificate.

`simple_cycle_signs` used `1u64 << v`. For `n < 64` the walk finishes, and odd/even agrees with the basis on every simple graph with `n ≤ 5` (1099 graphs) and on every signing of K4. At `n ≥ 64` the shift panics. Confirmed on a 65-vertex single edge.

`brute_clear` stops at the first clearing mask. On the held-out three triangles that pass measured `apply_generator` at 363 ops and `brute_clear` at 330, so the generator was more expensive. `investigate(..., None)` then added `naive_cycle_cost` (90) and reported 420. The tests only saw `363 < 420`.

`merge_euler_with_syndrome` compares Euler rank with a 0/1 odd bit. The odd triangle matches and, at that time, returned `NameOnlyMerge` after the values were compared. The even triangle returns `ConstructionsDisagree`.

`measure_report` added `macro_rules` line counts into the duplicate column. The encoding says a macro definition is not an expanded second copy. The duplicate column already counts an extra file with the same text. `sbe.rs` and `copy__sbe.rs` are that one extra file.

## Accept

On those 1099 graphs and all K4 signings, basis rank matches Euler rank, and basis-odd matches simple-cycle-odd. `square_grid` on the bowtie has level floors `[1, 1]` then `[0, 0]`. `residual` stays 1. `brute_clear` and the repair share `identify`; the bug was the padded op count, not a second syndrome. The fixture `expect`s did not fire. The contract tests call the shipped functions. The Python file runs the binary and XORs its own bowtie lists. Lean is the triangle gauge and the vanished-class split, not a Rust execution.

## Edits made after this reject, before the final disposition

These are implementer edits, not this pass's words.

- `heal_once` returns `ErasedDistinction` when a lowering move hits a protected edge, and also when the only sign-changing moves do not raise Φ. An unprotected move that raises Φ is `IncreasesPhi`. The odd triangle protected as itself is now `ErasedDistinction`. The test `erased_distinction_and_vanished_class_fail_closed` asserts that.
- `symmetry_cut` uses `fundamental_basis`'s own search cost and refuses `h1_dimension == 0`. A single edge and a 65-vertex one-edge graph both return `Err`. The test `symmetry_cut_and_burnside_refusal` asserts both.
- `simple_cycle_signs` keeps the visited set in 64-bit words addressed by `vertex % 64`. The 65-vertex graph does not panic.
- `apply_generator` flips the least edge of each unprotected odd basis cycle and confirms with `identify`. `investigate(None)` is `brute_clear` alone. `crystallization_beats_brute_and_repetition_is_not_a_law` asserts `apply_generator.ops < brute_clear.ops` on the held-out graph. The simple-cycle cost is not added to that denominator.
- An odd triangle whose rank equals the 0/1 syndrome weight returns `RankIsNotTheSyndrome`, not `NameOnlyMerge` and not `Ok`.
- The duplicate column is `duplicate_extras` only. `macro_rules` stays on its own row.
