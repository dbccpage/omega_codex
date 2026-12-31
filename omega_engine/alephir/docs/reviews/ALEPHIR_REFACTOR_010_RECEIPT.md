# ALEPHIR_REFACTOR_010 receipt: `FaithfulExpr`, blind IR-to-`Expr` replay without the target `.olean`, namespace split

AuthorityEffect: None.

Scope: TARGET 010 of `ALEPHIR_ADVERSARIAL_REVIEW_001.md`, the last phase. Phase 01-09 authority, provenance, schema, accounting, sync, export-pool, normal-form, census, audit and schema-mining contracts are kept: no existing command, schema version, record field or store layout changed. The exporter gains one opt-in flag (`--structured-names`); without it its output is byte-identical. `verified_mathematical_consolidation` **stays refused** (`archive-verification-unavailable`), see §2 last row and §7.

Labels: CHECKED (command run here, result shown), ARGUED (written argument, not machine-checked), OPEN (not done).

## Identity

| Item | Value |
|---|---|
| Starting commit | `a94a731b` (main, Phase 09 merge) |
| Branch / PR | `claude/alephir-refactor-10-blind-reconstruction`, draft PR (number in the PR) |
| Lean | 4.35.0 at `/opt/lean`; `lake build AlephIR aleph-export-ir aleph-blind-replay NormalFormsAlephIR AlephCore` and the 11 exported train + held-out `Aleph.«…»` modules of the frozen split: success except `Aleph.Core.«7.0.GenesisGroundAndFibers»`, which fails with the same 25 errors on main |
| Rust | `cargo test -j 1` per test target in `src/alephir`, `ulimit -v 6 GB` (Phase 09 §6 script): 214 passed, 0 failed |
| Python | `omega_engine/alephir/tests`: phase 10 file 23 passed; phase 08 live 8 passed; rest 760 passed, 22 skipped, 1 xfailed, 0 failed |

## 1. What was built

| Piece | File | What it does |
|---|---|---|
| Namespace split | `fm/lean/NormalForms/NormalFormsAlephIR.lean`, `fm/lean/Aleph/Core/1.2-2.0*.lean`, `fm/lean/Aleph/Core.lean`, atlas `ANA-000-ALEPH` references | The three colliding `namespace AlephIR` families are now `NormalForms.AlephIR` (normal-forms library), `AlephCore.IR` (Aleph core theory: `IR1Packet`..`IR4Closure`, `AbsorbedExpr`, `AlephCore.IR.SymbolGame`, `AlephCore.IR.ComponentBoundary`) and `AlephIR` (tooling: exporter, reconstruction, blind replay). |
| `FaithfulExpr` | `fm/lean/AlephIR/FaithfulExpr.lean` (`AlephIR.Faithful`) | Inductives `FName`, `FLevel` (zero, succ, max, imax, param), `FBinderInfo` (4 values), `FLiteral`, `FaithfulExpr` (bvar, sort, const with universe list, app, lam, forallE, letE with `nonDep`, lit, proj). No `fvar`/`mvar`/`mdata`: an exported closed term has none. Total projection `toAbsorbed : FaithfulExpr → Option AlephCore.IR.AbsorbedExpr`, embedding `embed`, predicate `InFragment`. |
| Boundary theorems | same file | `embed_toAbsorbed` (projection then embedding returns the term with binder names erased), `toAbsorbed_of_inFragment` / `inFragment_of_toAbsorbed` / `toAbsorbed_isSome_iff` (the projection is defined exactly on the fragment), `toAbsorbed_embed` (round trip on `AbsorbedExpr`), one `rfl` theorem per construct outside the fragment (`let`, `proj`, nat and string literals, implicit and instance-implicit binders, universe instances, universe parameters, `max`), `binderInfo_is_kept`. Axioms: `propext` only. |
| Blind replay | `fm/lean/AlephIR/BlindReplay.lean`, exe `aleph-blind-replay` | `oracle`: imports the target module (the only place it is ever loaded), checks that every record decodes to exactly the environment's constant (`Expr.equal` and `FaithfulExpr` equality, types and bodies), writes a held-out oracle file. `replay`: builds a fresh environment from `--import` modules and `--search-path` only, refuses if the target module is imported, its `.olean` is reachable, or the target is already present; decodes the statement (from the record or from an archive entry), replays the in-module closure with `Lean.addDecl` (kernel), adds the target with the chosen proof, checks stored type, axioms and oracle, writes `aleph_ir.blind-replay-receipt/v1`. `--targets-file` runs many targets in one process (records parsed once, modules imported once; each target starts from the same imported environment value). |
| Structured names | `fm/lean/AlephIR/ExportIR.lean` flag `--structured-names` | Adds `structured_names` (declaration, universe and binder names as name arrays) to each record. Needed because `Name.toString` is not injective on hygienic names (§4 R2). |
| Archive statements | `src/alephir/src/application/schema_mine_op.rs::archive_statements`, CLI `aleph-ir archive-statements --archive F --out S.jsonl` | Decodes a Phase 09 `aleph_ir.schema-dag/v1` archive and writes one rebuilt statement per entry (`name`, `level_count`, `type_tree`). Writes nothing on refusal. |
| Sweep | `omega_engine/alephir/experiments/blind_replay/run_phase10.py` | Phase 09 frozen split: mine train, encode held-out, decode it with `archive-statements`, then for each of the 8 held-out modules: full export, oracle, stage every loaded upstream `.olean` except the target, and replay in 4 modes (§3). |

Proof modes of `replay` and what each establishes:

| `--proof` | Target added as | `target_proof` | Verdict on success |
|---|---|---|---|
| `statement` | an auxiliary definition `N._aleph_statement : Sort l := <statement>` (a theorem's statement must be in `Prop`) | `none` | `blind-statement-verified` (no proof checked) |
| `archive` | the record's own proof term or definition body | `archive-term` | `blind-replay-verified` |
| `term-file:P` | a replacement proof elaborated blind from Lean source (term or `by` tactic block) | `replacement-term` | `blind-replay-verified` |
| any, on an inductive, constructor or recursor | the whole inductive block (`inductDecl`); the kernel generates the constant | `kernel-generated-from-block` | `blind-replay-verified` |

With `--statement-from S` the statement comes from an archive entry instead of the record; with `--proof archive` the record's proof term is then checked by the kernel *against the archive's statement* (universes renamed positionally). Without `--oracle` a passing run is `blind-replay-kernel-checked-no-oracle` (exit 3), never verified.

## 2. Obligations and how they are met

| Obligation (TARGET 010) | How it is met | Label |
|---|---|---|
| (1) Disambiguate the namespaces | `NormalForms.AlephIR`, `AlephCore.IR`, `AlephIR`; every reference in Lean and in the ANA-000-ALEPH atlas updated; `lake build NormalFormsAlephIR AlephCore AlephIR` | CHECKED (build; 7.0 failure is on main too) |
| (2) `FaithfulExpr` with an explicit total projection to `AbsorbedExpr` | `toAbsorbed` is a total function; the fragment is characterised exactly by theorems, not by comments | CHECKED (Lean, axioms `propext`) |
| (3) IR-to-`Lean.Expr` deserialization | `FaithfulExpr` decoder from `export-ir-v2` trees, `toExpr`/`ofExpr`; oracle on Mark: 151 records, 151 types and 136/136 bodies `Expr.equal` to the environment; every held-out module: 0 mismatches (§3) | CHECKED |
| Blind `addDecl`, importing only declared dependencies, never the target | target module never imported (refused), target `.olean` unreachable (refused if reachable), target module not among loaded modules (checked after import), in-module closure from records only | CHECKED (tests `target_olean_reachable`, `target_module_imported`) |
| Acceptance: hide `Mark.olean`, rebuild `Aleph.Mark.only_read`'s statement in an environment importing only `Init`, re-check a replacement proof via `addDecl`, `Expr.equal` vs held-out oracle | `replay --import Init --target Aleph.Mark.only_read --proof term-file:P --oracle O` with `P = fun r h X a => h _ X a id` and with `P = by intro r h X a; exact h _ X a id`: `blind-replay-verified`, imports `["Init"]`, `target_olean_reachable: false`, axioms within the three | CHECKED (tests `only_read_*`) |
| Reject a statement missing a universe parameter | `universe-out-of-range` (index ≥ declared count) and `undeclared-universe-param` | CHECKED (tests) |
| Reject implicit `BinderInfo` (a changed binder annotation) | kept exactly in `FaithfulExpr`; a flipped binder is refused `oracle-mismatch`. The kernel ignores binder info (the same proof term checks against a flipped statement), so this refusal comes from the oracle comparison, not from the kernel | CHECKED (tests `flipped_binder`, `archive_statement_correspondence`) |
| Reject a missing upstream constant | `missing-upstream-constant` | CHECKED (test) |
| Axioms within `{propext, Quot.sound, Classical.choice}` | `collectAxioms` on the target, exact names; anything else (including `sorryAx`, `native_decide` aux axioms) refused `unapproved-axiom` | CHECKED (test `axiom_in_closure`) |
| Earlier phases: "archive verification unavailable until Phase 10" | Phase 04 asks for one specific path before `verified_mathematical_consolidation` may be set: decode the archive, map each **substitution/consolidation transformation** to the declarations it relates, run the hardened verifier on exactly those relations, cover every transformation. This phase establishes per-entry statement reconstruction and proof checking (§3); it does **not** replay a consolidation relation (Phase 09 e-graph unions are still cited, not replayed), and the archive carries no proofs (proof terms come from the records). So the flag stays refused and `accounting.rs` is unchanged | ARGUED (scope), OPEN (consolidation replay) |

## 3. Results (CHECKED, `omega_engine/alephir/experiments/blind_replay/run_phase10.py /tmp/p10/run3`)

Report: `omega_engine/alephir/experiments/blind_replay/results/report.json` (run `/tmp/p10/run4`, final binary). The Phase 09 frozen split: 3 train modules mined, 8 held-out modules encoded into one `aleph_ir.schema-dag/v1` archive of **1,292 entries**, decoded by `aleph-ir archive-statements` (every entry decoded, all 1,292 matched to a held-out module). Every replay imports only the target's own imports from a staging directory that holds every upstream `.olean` and not the target's.

Oracle (decoder exactness, per module, records from `--include-internal --include-proofs --structured-names`):

| Module | Records | Types exact | Bodies exact | Mismatches |
|---|---|---|---|---|
| Apartness | 39 | 39 | 36 / 36 | 0 |
| GeneratedCounting | 64 | 64 | 55 / 55 | 0 |
| TallyArithmetic | 68 | 68 | 63 / 63 | 0 |
| SignedDifference | 76 | 76 | 73 / 73 | 0 |
| BoundedLoss | 318 | 275 | 211 / 211 | 0 (43 types refused: erased `mdata`) |
| Passage | 274 | 274 | 247 / 247 | 0 |
| ProbabilisticGluing | 167 | 167 | 158 / 158 | 0 |
| TransitionAlphabet | 710 | 706 | 626 / 626 | 0 (4 refused: erased `mdata`) |

Blind replay, 4 modes (verified = `blind-replay-verified` + `blind-statement-verified`):

| Mode | Statement from | Proof checked | Verified | Refused |
|---|---|---|---|---|
| `archive_statement` | archive entry | none (99 block constants: kernel-generated) | **1,269 / 1,292** (1,170 statement, 99 block) | 22 `mdata-erased` (a dependency's body), 1 `oracle-mismatch` (the oracle could not encode the environment's type, which carries `mdata`) |
| `archive_statement_archive_proof` | archive entry | record's proof term, checked against the archive statement | **1,148 / 1,292** | 144 `mdata-erased` |
| `record_statement` | record | none | **1,629 / 1,716** | 75 `mdata-erased`, 12 `unsafe-definition` |
| `record_archive_proof` | record | record's proof term | **1,488 / 1,716** | 216 `mdata-erased`, 12 `unsafe-definition` |

No `oracle-mismatch` that is a disagreement, no kernel rejection, no crash. Every refusal is a named fail-closed refusal: erased `mdata` (the export drops `Expr.mdata`, so the term is not exact), unsafe/partial definitions (`_unsafe_rec`), or a missing oracle entry. Sweep 1 (`/tmp/p10/run3`, previous binary) found two defects, fixed before this run: R15, R16.

## 4. Adversarial self-review

Assumed every claim wrong and looked for a counterexample.

| Id | Counterclaim tried | Result | Action |
|---|---|---|---|
| R1 | "The decoder is exact" | REFUTED at first: the oracle found records whose rebuilt binder names differed from the environment | R2 |
| R2 | "`Name.toString` names a binder uniquely" | REFUTED: hygienic names such as `x._@.Aleph.0.0.0.0.1.Mark._hyg.21` print the module component `0.0.0.0.1.Mark` unescaped, which reads back as numeric components | default records: macro-scoped strings refused `binder-name-ambiguous`, never guessed; `--structured-names` gives exact names, checked against the strings (`binder-name-disagrees`) |
| R3 | "Replay uses the target's artifact somehow" | not found: three independent checks (module not imported, `.olean` not findable on the search path, module not loaded after import); sweep stages every upstream `.olean` except the target and asserts it is absent | tests + `stage()` assertion |
| R4 | "The kernel check is asynchronous and a failure is only logged" | not found: a tampered *dependency* proof (`token_unique` given another theorem's body) is refused `kernel-rejected-dependency` with the kernel's type mismatch; a tampered target proof is refused `target-rejected` | tests `tampered_proof`, `tampered_dependency_proof` |
| R5 | "A failing replacement proof passes as `sorry`" | REFUTED: `by simp` elaborated with a logged error and a `sorryAx` term; it was refused only by the axiom check, under a misleading name | elaboration errors and `sorry` now refused `replacement-proof-elab-error`; test `tactic_proof` |
| R6 | "Statement mode proves the theorem" | REFUTED by wording: it checks no proof, but it reported `blind-replay-verified` | verdict `blind-statement-verified`, field `target_proof`; tests |
| R7 | "The kernel rejects a changed binder annotation" | REFUTED: Lean's kernel ignores binder info in definitional equality; the replacement proof checks against a statement with a flipped binder | stated in §2; the oracle refuses it; test |
| R8 | "Archive statement + archive proof was meaningful before" | it was refused outright; now added (proof checked against the archive's statement) | sweep mode 2 |
| R9 | "Batch receipts equal single runs" | CHECKED byte-identical on Mark (151 targets x 2 modes) and in a test with a refusing target | test `batch_receipts_equal_single_receipts` |
| R10 | "Every held-out constant replays" | REFUTED: unsafe/partial definitions (`_unsafe_rec`) and proofs with erased `mdata` are refused, not replayed | refusal codes `unsafe-definition`, `mdata-erased`, counted in §3 |
| R11 | "The block check compared proof terms of kernel-generated constants" | REFUTED by the sweep: archive statement + `--proof archive` on an inductive asked for a value that does not exist (`oracle-mismatch`, 3 in Apartness) | fixed, test `archive_statement_of_a_recursor` |
| R12 | "The oracle is independent" | it comes from a different process that imports the target; the replay reads only its JSON. It shares the decoder-independent encoder `FaithfulExpr.ofExpr` with the replay, so an `ofExpr` bug that loses information would hide on both sides | ARGUED: `ofExpr` is total on closed terms and the oracle also checks `Expr.equal` against the environment for every record |
| R13 | "Replacement proofs run no foreign code" | REFUTED: `term-file` mode needs `enableInitializersExecution`, so the imported upstream modules' initializers run | stated as a term of that mode (§7); `statement`/`archive` modes import without extensions |
| R15 | "Every record can be named as a target" | REFUTED by sweep 1: 42 private (`_private.Aleph.«…».0.…`) and macro-scoped targets were refused `target-name-undecodable`, since their strings do not read back | `--target` is matched against the records' name strings exactly; a string shared by two records is refused `target-name-ambiguous`; test `target_named_by_its_record_string` |
| R16 | "Oracle universe names decode from strings" | REFUTED by sweep 1: 14 archive statements in TransitionAlphabet failed the oracle because hygienic universe names (`v._@.….…_hyg.5`) are ambiguous strings | oracle writes `level_params_structured`; 0 such failures in the final run |
| R14 | "Phase 08 live test failures come from this branch" | REFUTED: the test exported within the 2 s racy window of `lake build`, so the Phase 05 fence refused it (`artifact-changed-during-export`) when the run was fast | test waits 2.5 s after building (fixture timing, no rule changed) |

## 5. Tests (CHECKED)

- `omega_engine/alephir/tests/test_phase10_blind_replay.py`: 23 live tests (oracle exact; ambiguous names refused; flag leaves default records unchanged; acceptance in statement, archive, term and tactic modes; every Mark declaration replays; target `.olean` reachable / target imported / missing upstream / dropped universe / undeclared universe / flipped binder / tampered proof / tampered dependency proof / axiom in closure / disagreeing names / erased mdata refused; archive-statement correspondence incl. M3 with replacement proof and with the record's proof; recursor from an archive statement; target named by its exact record string, shared string refused; batch equals single).
- `src/alephir/tests/r15_phase10_archive_statements.rs`: 3 tests (statements written, damaged archive refused with nothing written, ill-scoped substitution refused).

## 6. Test results

| Suite | Command | Result |
|---|---|---|
| Rust | per target `cargo test -j 1`, `ulimit -v 6000000` | lib 119, r2 5, r4 4, r6 11, r7 11, r8 2, r9 10, r10 25, r11 4, r12 4, r13 5, r14 6, r15 3, distinctions_parity 2, m1 3: **214 passed, 0 failed** |
| Python phase 10 | `python3 -m pytest omega_engine/alephir/tests/test_phase10_blind_replay.py` | 23 passed |
| Python phase 08 live | `.../test_phase08_audit_live.py` | 8 passed |
| Python rest | `omega_engine/alephir/tests` without the two above | 760 passed, 22 skipped, 1 xfailed, 0 failed |

## 7. Not done (OPEN)

- `verified_mathematical_consolidation` stays refused: consolidation relations (Phase 09 e-graph unions, substitution families) are not replayed as Lean proofs; the archive carries statements only.
- `ReconstructIR.lean` and `infrastructure/reconstruction.py` are unchanged and still label `type_of%` reconstructions as dependent. The blind path is the new exe; wiring the 12 Python tactic templates to `--proof term-file:` (a `by` block works) is not done.
- Archive-entry correspondence is modulo binder names and universe names (the archive stores neither); names are compared exactly only from records.
- Not replayed, by refusal: unsafe/partial definitions, terms with erased `mdata` (216 of 1,716 held-out proofs; the exporter drops `mdata`, so a modulo-`mdata` comparison would be a new, weaker correspondence), in-module axioms/opaque/quot, toolchain modules (Init/Lean/Std are imported, never replayed).
- `term-file` mode runs upstream initializers (R13).
- Mathlib not run (no Mathlib here); projects with Lake dependencies still cannot export (Phase 08).
- `ExportIR` keeps its top-level `namespace ExportIR`; only the three colliding families were renamed.
- Pre-existing on main: `Aleph.Core.«7.0.GenesisGroundAndFibers»` (25 errors), `NormalFormsCore.lean:228`, `Bridge.lean:63:6`.
- Windows: no live run.
