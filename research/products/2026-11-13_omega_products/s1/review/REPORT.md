# PR #95 review

Reviewed the product proposal and S1 implementation at
`b1b0088274aea41b95829e2eaba57a6ec442459a`, then integrated main
`34ed28a8659b2d51a5d2eba4b553fa0d5657a7dd` before final validation. This is a
new review record. The original S1 results, receipts, demonstration records,
design calculation, and source manifest remain unchanged.

**Findings and fixes**

1. **Required checks could miss the new Lean adapter.** The census was not a
   default Lake target, and its only comparison was ignored by ordinary Cargo
   testing. The explicit test also assumed that its imported Lean modules were
   already built. Added `AutoPHiddenChordCensus` to default Lake targets and a
   path-scoped required `autop_s1` gate using `--include-ignored`. The comparison
   first builds its scoped target, so it no longer depends on a previously
   populated `.lake` directory or gate ordering. The existing gate-catalog test
   now asserts this command and its critical dependency paths.
2. **The circuit calculation had no committed reproducer.** Added an independent
   Rust test that reads the actual TSV, rejects duplicate drivers and package
   pins, checks all 16 gate pin triples, evaluates all 512 input combinations,
   and compares them with direct endpoint equations. It also checks the netlist
   and SVG hashes in the existing design record. The required S1 gate watches
   the relevant circuit artifacts. This establishes a digital calculation,
   not an electrical test or a physical measurement.
3. **Main's Atlas consolidation broke three proposal links.** Updated their
   destinations to the preserved `atlas/archive/codex` pages and added a
   relocation note pointing to the active Atlas. The original raw inspection
   paths in `source_pins.tsv` are retained.

The Lake manifest was already committed with CRLF. Its attribute now preserves
that existing encoding and treats CR as part of the line ending, avoiding a
whole-file normalization while adding the small target declaration.

**Review scope**

Inspected parsing and bounded inputs, integer overflow, instrument selection
and ties, both-feasible preflight, observation ownership and ledger binding,
minimum-edit checking, typed stops/refusals, CLI replay semantics, source and
contract binding, and the declared proof boundaries. The parity planner and
vertex-label verifier remain separate. No production parser, planner, verifier,
or receipt format change was needed. Replayed fixture evidence remains distinct
from authenticated historical execution, and a checked plan remains distinct
from an applied edit.

Reviewed the schematic against its netlist and the manufacturer's package
pinout. The gate assignments match the [TI SN74HC86 datasheet](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf);
the controller schedule was checked against the [official Pico pinout](https://pip-assets.raspberrypi.com/categories/1005-raspberry-pi-pico-2/documents/RP-008301-DS-1-Pico-2-Pinout.pdf).
The proposal's limited digital/electrical claims remain appropriate. No board
was assembled, and no performance or novelty result was inferred.

No submitted GitHub reviews, inline threads, or discussion comments were present
when inspected. GitHub reported no hosted check runs, consistently with the
repository's local-check policy. Merge qualification therefore uses the local
commands and exact source hashes recorded in [results.json](results.json).

**Checks and limits**

The S1 suite now has 15 tests, all passing when its Lean comparison is enabled.
It retains the 1,024 word/mask cases, 25,088 priced policy cases, 50,176 checked
executions, and rejection of the 20 resealed semantic mutations. The added
netlist test reproduces 512 digital cases with 16 exact candidates and 128
flat-face input pairs. All product/S1 local Markdown links resolve.

The pinned Lean default build passes with 385 jobs, including the new census
target and main's RelabelNoether module. Fresh checks verify the same 25 existing
S1 source theorems and reviewed receipts. Their axiom sets remain within
`propext` and `Quot.sound`; S1 introduces no new formal theorem.

The first full Rust attempt failed because the gate-catalog regression test
still expected exactly three gates. That expectation was updated to test the
new required gate explicitly. The focused regression passes; final full-suite
results are recorded separately in `results.json` rather than replacing the
earlier failed log.

Final offline workspace build and tests pass: **3,452 passed, 0 failed,
6 ignored** across 368 harness results. All four ignored S1/chord-square Lean
comparisons were separately enabled and passed; the existing chord-square
suite passes all 10 tests. The other two ignored tests remain unrun. The
gate-catalog regression, format check, and whitespace check pass. Current main
was refreshed after these checks and remained at the integrated revision above.

The `local-gate` wrapper remains unavailable on PATH. Required commands are
executed directly. The advisory legacy selector does not discover tests in
`autop_s1` as a check crate, and still reports unwatched data and census paths;
the new required gate is independent of that advisory discovery mechanism.
Historical evidence files are snapshots of their named source, not live
certificates for subsequent changes. The two unrelated ignored tests and
environment-gated expensive mutation suites are not enabled by this review.

S2 remains a proposal requiring agreement. This review makes no new language,
hardware, swarm, or broad mathematical reconstruction claim.
