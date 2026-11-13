# Slice 06_mub, pass 2, part_1

- Sources: `anomalon/omega_engine/crates_rs/omega_mub/src` at cdbd787a9f ("A") and `theory_of_finite_quantum_mechanics/code/rust/src/mub` at e45ed2e13 ("T").
- Files in the list: 42 (21 A/T pairs).
- Skipped as already reviewed in `slice_06_mub.md`: 4 (A and T `lib.rs`; A `omega_native/basis_gluing_gate.rs` and T `native/basis_gluing_gate.rs`).
- Read in full: 19 A files (7,668 lines). The 19 T twins were read through the A file plus every T-only line in the `tonly` diff files (1,863 diff lines). 38 of 38 remaining files covered.
- Not read: none.

Reading method. Each A file was read from line 1 to its end. Fifteen A files carry the same 116-line `BoundaryRecord<hash>` block (a struct holding two u64 with a `try_admit` bounds check and one test). I read that block in full in six files and, for the other nine, confirmed by hash that the tail is the same text apart from the 8-hex suffix (`mub6_smale_sentry`, `mub_continuous_manifold_residue`, `mub_dita_seed_cover`, `mub_grand_unified_verifier`, `mub_haagerup_cover`, `mub_karlsson_volume_cover`, `mub_szollosi_deltoid_cover`, `mub_tao_cover`, `deep_run/tests.rs`). The block is dead code: nothing in the file calls it. Its comment "Mutation Accounting: killed=6" is not backed by anything in the source.

## Findings table

| Path | What it computes (one plain line) | Exact or float | Omega Codex match | Verdict | Notes |
|---|---|---|---|---|---|
| A:`bin/omega_mub_verify_all.rs`<br>T:`bin/mub_verify_all.rs` | Runs about 20 library checks in four groups (covers, chaining, nerve cocycles, moment SDP) and writes a receipt of pass bits. | exact in the callees (BigRational, Cyc24); this file only reads booleans | none | SUSPECT | Header lines 1-19 say it "evaluates and certifies" the whole pipeline. As wired it cannot finish: step 3.2 (lines 618-623) needs `b3.moduli_covering_closure && b3.no_complete_mub6`, and in `mub6_manifold_integration.rs` line 592 `no_complete_mub6 = moduli_covering_closure`, which rests on the fixture flag `coverage_closure_certified` = false. The fixture text itself says the run "stops at step 3.2" and that a committed receipt JSON with no producer reports closure true. If the flag were flipped, the success path would print "Covering closure certified" (line 628) and `overall_status: "CERTIFIED_ALL_CHECKS_PASSED"` (line 941) with a field named `no_complete_mub6` true: that would assert the open dimension-6 question from sampled points. `zero_float_discipline_verified` is read from a fixture (line 946; the comment says no check runs; fixture value false, and the fixture says the committed receipt reads true). Every pushed step has `passed: true` as a literal; failure is by early return, so `total_steps_failed` is always 0. Test (lines 1027-1034) asserts `Ok(1).is_ok()` and `Err(..).is_err()`: a tautology, under a "killed=6" mutation comment. T: same logic split into smaller functions; the same gate at T line 578; fixture values the same. |
| A:`deep_run/mod.rs`<br>T:`deep_run/mod.rs` | Collects about 30 sub-reports (most from another crate, `omega_quantum_physics::mub`) into one `DeepRunReport` and sets a final refusal. | n/a (aggregation) | IMG-05 only as topic | SUSPECT (weak) | `final_boundary` (line 454) says "The current run reproduces the d=6 pinned lower-bound witness", but `lower_bound_replay` (lines 468-479) returns `MissingProofObligation` with error "lower-bound replay unavailable", and the stated value "f(v*) = W = (88 + 3*sqrt6)/100" is a string, never computed here. `manifest_replay` and `upper_bound_replay` are the same kind of stub. `terminal` is the literal `TypedRefusal` (line 391). The gate inputs at lines 288-292 are literal false and 0. The refusals of full MUB(6), MUB(10) and general n are the honest part: it does not claim the dimension-6 problem settled. T: import paths renamed only. |
| A:`deep_run/tests.rs`<br>T:`deep_run/tests.rs` | 28 tests over the one cached `DeepRunReport`. | n/a | none | SKIP | Integration tests of the aggregator. What they pin: the three replays are `MissingProofObligation` (constants in `mod.rs`, so the test checks a literal); `terminal == TypedRefusal` (literal); full MUB(6) and MUB(10) end as `MissingProofObligation`. The numeric ones are real but belong to the other crate: d = 9 has 10 bases, 450 orthonormality checks and 3645 cross checks (line 359); d = 8 has 72 projectors; tensor lower control gives 3 bases in d = 6, 10, 26. About half the assertions are `contains("...")` on obligation strings typed in other modules. One test is `#[ignore]` for missing evidence files (line 75). Line 196 pins `dps == 460` and 72,000 Clifford elements from `d10_wall_status` (see part_2). T: import paths only. |
| A:`bin/mub6_conj2_verifier.rs`<br>T:`bin/mub6_conj2_verifier.rs` | For 7 exact triples (the product triple and six Fourier-family seeds) builds H = sqrt(6)·⟨u_j, w_k⟩ for each basis pair and calls the library check of the Matolcsi-Weiner identity on each; writes a hashed JSON report. | exact (Cyc24) | none | REFERENCE | Asserts each input is a mutually unbiased triple before use (line 78). Printed scope is fair: "finite-sample verification, not a proof" (line 219). Header line 6 states the literature chain "Conj2 + Conj3 implies MUB(6) = 3" as a conjecture chain, not a result. The identity check itself is in `mub6_matolcsi_weiner_conj2` (not in this part). Tests cover only the digest and the trailing newline. T: same; `expect` in place of the A helper trait. |
| A:`bin/mub6_gap_solver.rs`<br>T:`bin/mub6_gap_solver.rs` | Prints a registry summary, a catalog classification, four triad checks, then a fixed list of nine "frontier targets" sorted by typed-in points. | n/a | none | SKIP | Planning report. The targets, their points (100, 90, 75, ...), "estimated_cells" and status are literals (lines 121-313); the header says so ("declared", "does not verify those certificates"). The top target text says the classification of 6×6 complex Hadamard matrices is open. The timestamp is a fixture string (line 556). T: same list and text, refactored. |
| A:`bin/mub_grand_unified_verifier.rs`<br>T:`bin/mub_grand_unified_verifier.rs` | Compares SHA-256 of 21 artifact files with typed-in digests; regenerates 6 of them and compares JSON. | n/a | none | SKIP | Hash and replay glue. The receipt is honest by construction: `mathematical_certification: false`, `overall_verdict: "INCOMPLETE_MATHEMATICAL_CERTIFICATION"` (lines 170-185), exit code 2 unless `--integrity-only`. 15 of 21 artifacts are "digest only, not replayed". T: six file names lower-cased (`F6` to `f6`) with the same digests. |
| A:`bin/mub_quadratic_lift.rs`<br>T:`bin/mub_quadratic_lift.rs` | CLI: load a coefficient file, inspect a box, write a receipt. A also computes 72 − 12·(10035/4096). | exact | none | A: SUSPECT (weak). T: SKIP | A lines 6-112: `SeparationFloorWitness`, documented as the "positive exact floor ... for the pinned quadratic-transition columns". It is arithmetic on four typed constants (lines 77-80) giving 43623/1024; nothing ties them to any column, and the result is thrown away (`_floor`, line 138). The shape check `VARIABLES != 386 || EQUATIONS != 648` compares imported constants with literals. Test is the same `Ok/Err` tautology. T removes the whole block. |
| A:`bin/mub_continuous_manifold_residue.rs`<br>T:`bin/mub_continuous_manifold_residue.rs` | CLI for the box cover of the Fourier-family torus: parse flags, run, print counts, write JSON twice. | exact (BigRational in the callee) | none | SKIP | CLI glue. A checks the report before writing (6 seeds, leaf counts add up, `complete` iff no uncertified boxes; lines 41-73) and exits 2 if boxes remain. T drops both admission functions (no `admit_` in the T file). Header: "complete" means the bisection ended, nothing more. |
| A:`bin/mub_tao_cover.rs`<br>T:`bin/mub_tao_cover.rs` | CLI for box covers around the Tao matrix triple. | exact in the callee | none | SKIP | CLI glue. A refuses a cover whose gap string is not a positive fraction (lines 22-58). T replaces this with `assert!(cert.complete && cert.uncertified == 0)` and drops the gap check. |
| A:`bin/mub_dita_seed_cover.rs`<br>T:`bin/mub_dita_seed_cover.rs`<br>A:`bin/mub_haagerup_cover.rs`<br>T:`bin/mub_haagerup_cover.rs`<br>A:`bin/mub_karlsson_volume_cover.rs`<br>T:`bin/mub_karlsson_volume_cover.rs`<br>A:`bin/mub_szollosi_deltoid_cover.rs`<br>T:`bin/mub_szollosi_deltoid_cover.rs` | CLIs for four box-cover runs: parse flags, call one library cover, print counts, write JSON (with SHA-256), exit non-zero if boxes are left uncertified. | exact in the callees | none | SKIP | CLI glue, four near copies. None claims more than "the bisection finished on the stated region". T: flag parsing refactored, artifact path changed; no change of result. |
| A:`bin/mub6_smale_sentry.rs`<br>T:`bin/mub6_smale_sentry.rs` | CLI: load an exported equation system and coefficients, run inspect or contract, write a receipt. | exact in the callee | none | SKIP | CLI glue. T re-implements the flag matching with index checks; same three modes. |
| A:`bin/mub6_prompt05_campaign_checks.rs`<br>T:`bin/mub6_prompt05_campaign_checks.rs`<br>A:`bin/mub_szollosi_triad_search.rs`<br>T:`bin/mub_szollosi_triad_search.rs`<br>A:`bin/mub_tao_confluence_verifier.rs`<br>T:`bin/mub_tao_confluence_verifier.rs` | CLIs: call one library function, print, write JSON. | n/a | none | SKIP | CLI glue. `mub_szollosi_triad_search` A adds a count sanity check (valid ≤ total). `mub_tao_confluence_verifier` A adds a one-mode-only bit mask and a 65,536-byte stdin limit, each with a real test. T: crate path only (triad, prompt05) or a simpler flag count (confluence). |
| A:`bin/omega_mub_emit.rs`<br>T:`bin/mub_emit.rs`<br>A:`bin/mub_deep_run.rs`<br>T:`bin/mub_deep_run.rs` | CLIs: pick one of five diagnostics and write its JSON; print the deep-run report. | n/a | IMG-05 loosely (d + 1 cap) | SKIP | CLI glue. Both A files open with `MubBasisCensus::try_new(2, 3)`: a rule "bases ≤ d + 1" applied to the literals 2 and 3, labelled "Exact carrier witness". It is a bounds check on constants, not a construction of the three qubit bases. T removes it from `mub_deep_run` and from `mub_emit`. |

## Read log

Skipped (already in `slice_06_mub.md`): A:`lib.rs`, T:`lib.rs`, A:`omega_native/basis_gluing_gate.rs`, T:`native/basis_gluing_gate.rs`.

| File | How read |
|---|---|
| A:`bin/mub6_conj2_verifier.rs` (398) | full |
| T:`bin/mub6_conj2_verifier.rs` (239) | via twin-only (17 lines) |
| A:`bin/mub6_gap_solver.rs` (676) | full |
| T:`bin/mub6_gap_solver.rs` (527) | via twin-only (190 lines) |
| A:`bin/mub6_prompt05_campaign_checks.rs` (156) | full |
| T:`bin/mub6_prompt05_campaign_checks.rs` (33) | via twin-only (2 lines) |
| A:`bin/mub6_smale_sentry.rs` (241) | full (tail block by hash) |
| T:`bin/mub6_smale_sentry.rs` (187) | via twin-only (120 lines) |
| A:`bin/mub_continuous_manifold_residue.rs` (338) | full (tail block by hash) |
| T:`bin/mub_continuous_manifold_residue.rs` (145) | via twin-only (49 lines) |
| A:`bin/mub_deep_run.rs` (86) | full |
| T:`bin/mub_deep_run.rs` (25) | via twin-only (2 lines) |
| A:`bin/mub_dita_seed_cover.rs` (370) | full (tail block by hash) |
| T:`bin/mub_dita_seed_cover.rs` (335) | via twin-only (236 lines) |
| A:`bin/mub_grand_unified_verifier.rs` (390) | full (tail block by hash) |
| T:`bin/mub_grand_unified_verifier.rs` (285) | via twin-only (76 lines) |
| A:`bin/mub_haagerup_cover.rs` (348) | full (tail block by hash) |
| T:`bin/mub_haagerup_cover.rs` (194) | via twin-only (103 lines) |
| A:`bin/mub_karlsson_volume_cover.rs` (304) | full (tail block by hash) |
| T:`bin/mub_karlsson_volume_cover.rs` (154) | via twin-only (65 lines) |
| A:`bin/mub_quadratic_lift.rs` (172) | full |
| T:`bin/mub_quadratic_lift.rs` (44) | via twin-only (18 lines) |
| A:`bin/mub_szollosi_deltoid_cover.rs` (298) | full (tail block by hash) |
| T:`bin/mub_szollosi_deltoid_cover.rs` (150) | via twin-only (70 lines) |
| A:`bin/mub_szollosi_triad_search.rs` (200) | full |
| T:`bin/mub_szollosi_triad_search.rs` (49) | via twin-only (2 lines) |
| A:`bin/mub_tao_confluence_verifier.rs` (297) | full |
| T:`bin/mub_tao_confluence_verifier.rs` (116) | via twin-only (76 lines) |
| A:`bin/mub_tao_cover.rs` (390) | full (tail block by hash) |
| T:`bin/mub_tao_cover.rs` (178) | via twin-only (122 lines) |
| A:`bin/omega_mub_emit.rs` (191) | full |
| T:`bin/mub_emit.rs` (152) | via twin-only (61 lines) |
| A:`bin/omega_mub_verify_all.rs` (1036) | full |
| T:`bin/mub_verify_all.rs` (1025) | via twin-only (375 lines) |
| A:`deep_run/mod.rs` (610) | full |
| T:`deep_run/mod.rs` (480) | via twin-only (57 lines) |
| A:`deep_run/tests.rs` (1167) | full (tail block by hash) |
| T:`deep_run/tests.rs` (1039) | via twin-only (22 lines) |

Outside the list, to settle one claim, I looked up three lines: `omega_native/mub6_manifold_integration.rs` lines 528, 566-567, 592 (A), and the fixture files `fixtures/omega_mub_verify_all.json` and `fixtures/mub6_manifold_integration.json` in both copies. Those files are not reviewed here.

## Not read

None.

## Part findings

- No PORT-NOW and no FILLS-GAP in this part. 34 of the 38 files are command-line wrappers or their tests; nothing here corresponds to `code/python` or to a DAG node beyond the topic of IMG-05.
- SUSPECT: A:`bin/omega_mub_verify_all.rs` and T:`bin/mub_verify_all.rs`. The header says it certifies the pipeline. It always stops at step 3.2 (A lines 618-623, T line 578) because the closure flag is a fixture set to false. Its only success path would report `no_complete_mub6` true and "Covering closure certified" from sampled points, which would state the open dimension-6 question as settled. The fixture notes that committed receipt files (no producer) already say true for closure and for `zero_float_discipline_verified`. Treat any `omega_mub_verify_all_receipt.json` or `mub_target_b3_manifold_integration_receipt.json` in those repos as not evidence.
- SUSPECT (weak): A and T `deep_run/mod.rs` line 454 says the run "reproduces the d=6 pinned lower-bound witness"; lines 468-479 return a stub saying the replay is unavailable. The value (88 + 3·sqrt 6)/100 appears only as a string.
- SUSPECT (weak): A:`bin/mub_quadratic_lift.rs` lines 6-112, a "separation floor witness" that is 72 − 12·10035/4096 from typed constants, unused. T dropped it.
- Useful to know: A:`bin/mub_grand_unified_verifier.rs` hard-codes `mathematical_certification: false` and lists five pending obligations (lines 170-185). This is the legacy code's own statement that the dimension-6 work is not a proof.
- Difference A to T that matters: T removed the report admission checks in `mub_continuous_manifold_residue` and the gap-sign check in `mub_tao_cover`. T did not change any mathematical result in this part.
- REFERENCE: `bin/mub6_conj2_verifier.rs` is a small, clear driver for an exact check on 7 triples. Its value depends on the library module `mub6_matolcsi_weiner_conj2`, which is outside this part.
