# PR #115 review

Reviewed 2026-11-14 against main through
`aa341da18964a541efe9cb4bba1c9fbdc65e4f77`. Implementation/integration revision:
`0c6f1a322d77be90a7af2f737a81339fcb30b19a`.

The review covered the Rust core adapter, Lean typing/evaluation/relational
semantics, C5 authority boundary, theorem audit, mutation witnesses, and gate
configuration. No further S3 semantic defect was identified. The existing
narrowing to expanded core expressions is explicit and justified; the complete
Rust compiler and JSON bridge are not proved correct.

Integrating current main changed the Lake source closure. The gate now selects
the separate [review receipt](lean_receipt.json); the original S3 receipt and
results remain unchanged. All 49 printed theorem statements and their axiom
dependencies agree with the earlier receipt: 12 use no axioms, 18 use only
`propext`, and 19 use `propext` and `Quot.sound`. Standard JSON transport remains
outside this proof library and additionally depends on `Classical.choice`.

The exact statements remain in the receipt. In particular, successful core
checking supplies a typing derivation; successful execution returns a value of
that type. Query/join results retain successful predicate/projection hypotheses.
Successful sequential sums agree with mathematical sums within the Nat64 bound.
C5 minimum repair compares permitted edit masks on the supplied five-edge board
using Hamming edit count, with supplied hidden completion and issued ledger.
None of these statements establishes physical witnessing or a speed advantage.

## Local validation

[results.json](results.json) records commands, exit codes, durations and raw-log
hashes. Raw logs are retained locally in `.lake/pr-review/s3/`.

- Rust workspace build and execution: 3,544 passed, zero failed, 10 ignored.
  This run preceded the final main integration, which adds only the independent
  Woland final-candidate module, its Lake registration, and four Rust tests.
  Those four tests and the affected Lean/census/receipt gates were rerun on the
  final integration. Default counts include opt-in functions that return early;
  the explicitly enabled suites are listed below.
- Full pinned Lean build on the final integration: 397 jobs passed.
- S1: 15 tests passed with its Lean comparison enabled. S2: 25 passed, one
  ignored. S3: three passed with its Lean comparison enabled, both during
  explicit review recording and again with recording disabled.
- S3 re-executed 4,848 Lean requests, including 2,048 C5 cases; zero mismatches.
  Seventeen binding mutations, four expression mutations, and ten targeted
  definition mutations were checked.
- Live library census: 14 tests passed on the final integration. Fisher's two
  test targets compile; AutoP formatting and Git whitespace checks pass.

An initial Fisher compilation overlapped the full workspace execution and hit
Windows error 5 when Cargo attempted to replace a running executable. The
serialized retry passed without source changes. Both attempts are recorded.
This repository uses local gates and has no hosted Actions result for this PR.

The original clean-build replay is preserved in the earlier S3 evidence. This
review uses the existing local build cache and does not represent its reruns as
another clean-build experiment. S4 and physical acceptance are separate.
