# Task-bound priced feature replay

`TaskBoundReplay.lean` exports `task-bound-replay-v1.json` from the actual Lean execution of the E1 `tied-feasible` task. The trusted caller supplies the original task to Rust in a separate file. Each receipt references that task by ID and the SHA-256 digest of its compact UTF-8 JSON, with lexicographically sorted object keys and every array in original order. The digest covers the original cases, base, need and its codomain, instrument identifiers, prices, permitted readings and budget.

The original base on four cases is `[0,0,1,1]`. Instrument `first-pair` costs one unit and resolves `(0,1)`. Instrument `second-pair` costs one unit and resolves `(2,3)`. After the first event the second demand is still active. The exported report retains the base and both readings for each original case. Its ordered fiber labels are `[0,1,2,3]`. Either `both` or `inverse-both` can instead resolve both demands in one two-unit application. The three plans tie at cost two.

The separate original passage licenses both one-unit extensions following its calibrated `[2,3]` base column. Lean proves both unit passage certificates and the equality of the resulting three column readings with the priced task's base and two selected instrument readings. The original passage also authorizes the column `[0]` in the same state. This task's predeclared table excludes that column. The two-unit single-instrument alternatives use the priced-feature contract.

## Wire contract

`aleph.priced-feature-replay.v1` accepts a JSON object containing `format` and `receipts`. Each receipt supplies `task`, `taskBinding`, `outcome`, `initial`, `selected`, `trace`, `cost`, `report` and `normal`. A trace event supplies its instrument ID and original table ordinal, cumulative `spent` and all ordered pairs still active. A report row supplies `base` and the acquired `bits`. Positions refer to the unchanged original enumeration. The per-case need is available to the verifier. The search policy sees the E1 announced endpoints and approved instrument data.

For each event the Rust checker looks up and charges the original price, appends its actual bit to each original case, and invokes the existing `normal_forms` functional-dependency kernel on the resulting rows. It checks every supplied pair and the final readings and ranks. Positive prices, case and instrument identifiers, original table order and budget constrain the full trace. Arithmetic on nonnegative JSON integers uses `BigUint`.

| Mathematical verdict | Evidence checked |
| --- | --- |
| `alreadyAdequate` | The unmodified original projection has no active pair. |
| `repaired` | At least one funded admitted event runs from an obstructed initial projection and the final projection has no active pair. |
| `poolRefused` | `witness` identifies an active original pair agreeing under every instrument in the pool. |
| `budgetRefused` | The full pool can separate each active original pair and every subset within budget leaves at least one unresolved. |

Optional `minimumTies` claims the complete set of minimum-cost selections. Rust evaluates every subset of the ordered pool and verifies the submitted selection is among those ties. Both refusal certificates have empty execution traces. An empty domain is image-adequate. On the declared empty need codomain the total decoder can still be impossible.

The parser reports `InvalidInput` for malformed tasks, indices, or typed receipts. It reports `InvalidCertificate` for a well-formed claim that disagrees with the task or execution, and `Unsupported` for a future version, exceeded supported capacities, or an inconclusive policy. The supported search fragment admits up to twelve original cases and eight predeclared features.

## Verification

The Lean module `Aleph.«0.8.2.3.0.TaskBoundReplay»` proves the residual-pair interpretation, exact fiber-label kernel and normalized obstruction membership, positivity of each repair charge, preservation of each previously acquired prefix, reconstructed evidence for an accepted trace, funded image adequacy, universal incapability for a witnessed pair, and budget refusal for the complete mask language. Its concrete certificate and both original passage operations also reduce in Lean. The wire parser, digest binding, minimum-tie computation and deployed Rust code have executable evidence. A universal Lean-to-Rust correspondence proof remains open.

The comparison covers 41 receipt and boundary cases, four whole-task or packet boundaries, and the original passage unit controls. The exhaustive two-case grid checks 3,396 possible typed claim/trace combinations across 438 tasks with zero, one or two cases, binary base/need/feature columns, one instrument priced at one or two, and budgets zero through two. The actual greedy, exhaustive and witnessed policies also supplied 174 decisions on the ten controls and 48 fixed holdouts. Their success, refusal and scope outcomes agreed with Rust replay. The two exact policies supplied their minimum-cost alternatives for independent recomputation. The separate finite-report readout checker also verified all 107 distinct execution prefixes on the 56 bounded, well-formed tasks. It returned the same 467 remaining pairs before and after normalization, and its statement digest matched every original readout request.

From the repository root, build the checker with `cargo build --locked --manifest-path code/rust/Cargo.toml -p priced_feature_replay`. From `fm/lean`, run the following after building Aleph.

```sh
lake env lean --run verification/TaskBoundReplay.lean > /tmp/aleph-task-replay.json
python3 verification/check_task_bound_replays.py \
  --checker ../../code/rust/target/debug/priced_feature_replay \
  --export /tmp/aleph-task-replay.json --exhaustive
```

The `--decisions` option accepts JSONL emitted by `verification/priced_features/Benchmark.lean`. `--tasks` identifies its frozen input and `--exact-policy` requests verification of the exhaustive or witnessed policy's full minimum-cost ties. Repeat `--decisions` to combine policy runs. Supplying the separately built `--readout-checker /path/to/finite_report_readouts` compares all distinct execution prefixes in its supported scalar range. The task-bound checker can also be invoked directly with `priced_feature_replay original-task.json < packet.json`.
