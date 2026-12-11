# Finite report representation experiment

The input is an ordered table of unsigned 64-bit source identifiers and reported values, using the rows of `aleph.finite-report.v1`. A repeated source must have the same reported value. Each frame carries the source identifiers in their supplied order. Its public readouts use positions in that enumeration.

The **equality task** preserves all pairwise report equalities. The **exact task** also returns the original value at every position. For either task an independently supplied demand yields an obstruction at two distinct positions precisely when their reports agree and their demands differ. The Lean theorem `accepted_row_obstruction_iff` covers arbitrary demands on positions. `canonical_readout_iff` proves equivalence of exact decoder existence for any output type on the finite source domain. It composes the two report translations supplied by the original natural-valued `FactorsOn` criterion. A single-row report assigning 7 and one assigning 8 have the same canonical word. The literal dictionary in an exact frame supplies the information needed to choose between them.

## Protocol

Each split has eight cases from each of six families. Single-class, sparse unique, long runs, alternating, late duplicate and permuted cases occur in all three splits. Late duplicates repeat earlier source identifiers and values at the end. Permuted cases shuffle the enumeration. Disjoint length intervals also make it impossible for an entire canonical word to occur in two splits.

| Split | Generator seed | Rows per case | Cases |
| --- | ---: | ---: | ---: |
| Training | 371 | 8–23 | 48 |
| Validation | 941 | 24–39 | 48 |
| Held out | 1879 | 40–63 | 48 |

Every candidate sees the same ordered rows and uses the same declared readout. The primary cost is the entire frame length in bytes, including format, task, encoding tag, row count, ordered source identifiers, class count where needed, labels or values and the exact-task dictionary. The four encodings are raw unsigned values, canonical unsigned labels, bit-packed canonical labels and run-length canonical labels. Every integer field uses minimal unsigned LEB128. The codec specifies label bit ordering, padding and run termination.

The fitted policy chooses runs when row count is at least a threshold times the number of contiguous equal-value runs. It chooses packed labels otherwise. Training compares the six thresholds 2, 3, 4, 6, 8 and 12 by total wire bytes. The top two go to validation. Ties select the smaller threshold in both stages. The selected policy and fixed alternatives are scored on held-out cases. A per-case minimum over packed and runs compares the fitted policy with exhaustive selection in its same candidate class. A second minimum considers all four encodings. The timed exhaustive selectors construct all candidate frames, including candidates they discard. The receipt records ties under the byte metric.

The Python encoder/decoder also exhausts all 9,331 ordered inputs of length at most five over two source identifiers and three report values, under both tasks and all four encodings. The additional corpus includes the native Lean fixture, its reordered enumeration, deliberately wrong first-occurrence labels, false merges, false splits and inconsistent sources. The byte reader checks bounds, canonical class coverage and order, minimal integers, lengths, padding, dictionaries and run boundaries. An out-of-enumeration index is invalid. An exact-value query against an equality-only frame is unsupported. Both have distinct outcomes from a valid obstruction.

## Replay

From `fm/lean`, build the actual Lean target and run the benchmark.

```sh
lake build Aleph
python3 verification/benchmark_finite_reports.py --fit
python3 verification/benchmark_finite_reports.py --score verification/finite_report_benchmark.json
```

The scorer recomputes training and validation and requires agreement with the recorded selection before constructing the held-out split. It runs the native Lean checker, the existing Python finite-report checker and the Rust `normal_forms` example. The Rust readout envelope uses `aleph.finite-report.readouts.v1`. Each request contains the original ordered row type, a certificate and one supplied demand value per position. Verified answers include SHA-256 of the compact JSON array containing the readout format, original fiber implementation Git blob, rows, certificate and need. The independent scorer rechecks that binding and records the request and answer byte counts. The Rust adapter reconstructs last-occurrence ranks by a reverse pass, rejects malformed inputs and certificates, then calls the existing functional dependency kernel on both the original reports and the reconstructed ranks. The tested demands are the original value, its zero status, the source identifier, and the row position. The last demand can distinguish two occurrences of one source. The pair oracle reads the original rows directly. The Lean results apply at their quantified types. Agreement of the executable entry points is measured on the recorded cases.

Pass `--measure` to measure each encoder/decoder pass with monotonic elapsed time. A separate pass measures peak traced Python allocation. These measurements describe the running host. The receipt also counts the shared Rust crate source, the repository Lean proof dependency closure, the adapters and the fixture. The stored JSON receipt has its own file size and can be counted with `wc -c verification/finite_report_benchmark.json`. Dependency runtimes and standard libraries are supplied by the selected Lean, Rust and Python environments. Wire bytes, source bytes and per-run resource use answer different cost questions.

The normal-forms contract catalogue identifies the separation-cost, split-retraction and compilation contracts. Their declared measures and representation boundaries guide this experiment. The deployed collision operation comes from `normal_forms::ir::evaluate_nf_kernel_with` in functional-dependency mode, with typed unsigned inputs and position keys. The task-specific permitted operations and their transition receipts belong to the passage checker.
