# ALEPHIR_REFACTOR_001 — Phase 01/10 receipt: verification soundness

AuthorityEffect: None.

| Item | Value |
|---|---|
| Review | `ALEPHIR_ADVERSARIAL_REVIEW_001.md`, TARGET 001 (merge `99b4836b`) |
| Start commit | `32b971a21141dc007e1ae0f94a7b7a2bfeffc4b8` (`origin/main`, re-fetched before commit: unchanged) |
| Implementation commit | `1da4a40e96669287278c506ea7c2341222d59942` |
| Review-repair commit | `b22a7c4425790759683d61849136b9ae69707352` (final implementation; this receipt update is the next commit) |
| Branch | `claude/alephir-refactor-01-verification` |
| Toolchain | Lean 4.35.0 (`eb6cafb7`), Lake 5.0.0-src+eb6cafb, rustc/cargo 1.100.1, Python 3.13.18, Linux x86_64 |

## Files modified

- `fm/lean/AlephIR/ReconstructIR.lean` — `sameBinderInfo`, `statementCorrespondence`, audit always checks it; receipt fields.
- `fm/lean/AlephIR/DemandCheck.lean` — `parseInput` validation; `checkOneDemand`/`checkDemands`/`checkTransitions`/`decide` built on `checkPairForDemand`; bridge theorems; `canon` structured signatures.
- `omega_engine/alephir/aleph_ir/infrastructure/verify_common.py` — `STANDARD_AXIOM_POLICY`, `REPLAY_LEAN_OPTIONS`, `PEmpty` vacuity head.
- `.../verify_replay.py` — allowlist, warningAsError, conflicting-census refusal, `kernel_checked`/`policy_checked`/`axiom_policy` fields.
- `.../verify_elaborated.py` — `_universe_correspondence` gate, `restriction`/`universe_correspondence` verdict fields, vacuity at any level and any binder role.
- Tests: four new `tests/test_*_phase01.py`; `test_ir003_contract.py` row 14 expectation tightened (see D3); `test_aleph_ir_v0.py` OOB fixture now sends `"demands": []` (missing `demands` is now refused).

No schema version change. New row/verdict fields are additive. Demand-check `partition` values changed from opaque strings (`"c0"`) to class ids (`0`); no production consumer reads them (searched `omega_engine/`).

## Defects

### D1 — ReconstructIR universe/type bypass

- **Original behaviour:** with `regenerated = false` and a polymorphic target, type, universe arity and binder checks were skipped; `==` (`Expr.eqv`) ignores binder annotations in every mode.
- **Negative control:** `tests/test_reconstruct_audit_phase01.py` (13 live cases, `lean -DwarningAsError=true`, as `reconstruction._replay` runs it). Old checker (`ALEPH_RECONSTRUCT_CHECKER=<HEAD copy>`) issued receipts for 5 bad cases: universe collapse `.{w,w}` for a `.{u,v}` target, `type_of% @poly.{0}`, wrong statement on a polymorphic target, implicit→explicit binder change, `def` original.
- **Repair:** `statementCorrespondence` runs in both modes: equal arity, distinct generated params, positional instantiation (renaming allowed), `Expr.eqv` plus `sameBinderInfo`. The original must be `.thmInfo`. Receipts carry `reconstruction_mode` (`dependent-type-of` / `regenerated-statement`) and `independent_reconstruction: false` always.
- **Final behaviour:** all 9 refusal cases refused with the expected reason; 4 valid cases (monomorphic, polymorphic regenerated with renaming, polymorphic `type_of%`, two-parameter renaming) receipted.
- **Evidence:** `python3 -m unittest tests.test_reconstruct_audit_phase01` → 4 tests OK.
- **Remaining limitation:** no reconstruction is certified independent; regenerated statements are still derived from the exported record (Phase 10).

### D2 — verify_replay axiom bypass

- **Original behaviour:** only `sorryAx` was rejected. Old code promoted `Bad.iffAx` (direct and behind imported theorems) and `decide +native` as `proved-logical-iff`, full-domain, `edge_promoted=True`.
- **Negative control:** `tests/test_verify_axiom_policy_phase01.py`: constructive, `Classical.choice`, direct custom axiom, axiom behind 3 imported declarations in a second module, imported `sorry`, direct `sorryAx`, `decide +native`, missing / malformed / mismatched / conflicting `#print axioms` census.
- **Repair:** transitive census from Lean's `#print axioms` (already transitive; existing infrastructure) checked against `{propext, Quot.sound, Classical.choice}`; anything else → status `rejected-unauthorized-axiom`, never a verdict. `-DwarningAsError=true` (with `-Dlinter.unusedVariables=false`, a binder-name style lint) on Trial and Checked compiles. A census line repeated with a different list raises.
- **Final behaviour:** unauthorized proofs are `class=unresolved`, `evidence=UNRESOLVED`, `edge_promoted=False`, with `kernel_checked=True, policy_checked=False`. Lean 4.35 compiles `decide +native` to an auxiliary axiom `<thm>._native.decide.ax_*`, rejected by the same allowlist. Direct `sorryAx` now fails at trial (warning → error).
- **Evidence:** `python3 -m unittest tests.test_verify_axiom_policy_phase01` → 10 tests OK.
- **Remaining limitation:** a malformed census raises `RuntimeError` (no rows) rather than returning labelled refusal rows. See F01 below for the census authority.

### D3 — verify_elaborated universe specialization and PEmpty vacuity

- **Original behaviour:** `@A.U.{0} ↔ @B.V.{0}` and `A.W.{u,u} ↔ B.W.{u,u}` promoted as full-domain; `∀ h : PEmpty.{1}, …` promoted as conditional; `∀ x : PEmpty.{1}, A.E x ↔ B.E x` promoted full-domain. A valid universe permutation fixed by the telescope was refused.
- **Negative control:** `tests/test_verify_universe_vacuity_phase01.py` (12 live cases + unit). On the old tree: 7 failures, 7 errors (missing fields).
- **Repair:** `_universe_correspondence`: each head at its declaration arity, only `["u", i]` levels, distinct, same parameter set on both heads; identity, or a permutation whose parameters all occur in both telescopes (binder types then compared under it). Failure → `specialized-agreement` with `restriction="universe-specialized"`, not promoted. Applies to full-domain, declaration-Eq, rfl and conditional verdicts; separating witnesses stay instances. `PEmpty` is vacuous with any level arguments, and a vacuous binder in any role (premise or domain) gives `vacuous-no-promotion`. A vacuous statement is not called false.
- **Final behaviour:** the cases above are refused; genuine polymorphic, renamed, telescope-fixed permutation and inhabited-domain equivalences promote.
- **Evidence:** `python3 -m unittest tests.test_verify_universe_vacuity_phase01 tests.test_ir003_contract` → 25 tests OK. `test_ir003_contract` row 14 (`@A.U.{0} ↔ @B.V.{0}`) previously asserted full-domain; it was the defect and now asserts `universe-specialized`.
- **Remaining limitation:** vacuity detection is by head (`False`, `Empty`, `PEmpty`); other empty types (`Fin 0`, `0 = 1` premises) are not detected, and verdicts now say so (F03). Conditional promotion still does not require general arguments (`0 = 0 → A.Pt 0 ∧ B.Q0 0` is promoted as conditional only).

### D4 — DemandCheck delimiter collision, silent malformed input, disconnected proof

- **Original behaviour:** report `["s","s|str:s"]`, `t=[1,0]` accepted with `stable_classes=1` (two distinct reports merged); `"demands": {"bad":1}`, `"transitions":"oops"`, missing keys and duplicate carriers accepted with exit 0; `checkPairForDemand` unused.
- **Negative control:** `tests/test_demand_check_phase01.py`, live CLI. Old binary (`ALEPH_DEMAND_CHECK_BIN`): 12 failing subtests, plus the exhaustive oracle catches the collision.
- **Repair:** `parseInput` validates the whole contract first (missing vs malformed `demands`/`transitions`, objects, `name`, lengths, Nat targets in range, duplicate carriers/names, unknown top-level fields) → `refused`, exit 11. Explicit `[]` is a valid empty set. Acceptance is `decide`, built only from `checkPairForDemand`; transition stability is the same pair check on the composed vector `report ∘ t`. Signatures are `List Nat`.
- **Mathematical obligations established (Lean, axioms ⊆ {propext, Quot.sound, Classical.choice}):** `checkOneDemand_none_iff`, `checkOneDemand_some_sound`, `checkDemands_none_iff` (↔ `PreservesAll`), `stableUnder_iff_checkOneDemand`, `checkTransitions_none_iff` (↔ `StableAll`), `decide_accepted_iff` (accepted ↔ `PreservesAll ∧ StableAll`), `canon_eq_iff` (renumbering keeps exactly the signature distinctions).
- **Final behaviour:** all refusal cases exit 11 with the documented code; deterministic exhaustive comparison against an independent set-partition oracle (n ≤ 3, delimiter-laden labels, all maps; plus two-transition cases) agrees on outcome and partition.
- **Evidence:** `lake build AlephIR aleph-demand-check` OK; `python3 -m unittest tests.test_demand_check_phase01 tests.test_aleph_ir_v0` → 14 tests OK.
- **Remaining limitation:** `refinePartition` is not proved coarsest (see F05). `jsonKey` numbers use `JsonNumber.toString` (e.g. `1` vs `1.0` distinct).

## Promotion boundary (01E)

Searched `edge_promoted`, `full-domain-logical-equivalence`, `CHECKED`, `proved`, `accepted`, `regenerated` across `omega_engine/alephir` and `src/alephir`. Promotion is set only in `verify_elaborated` verdicts consumed by `verify_replay` rows, and a verdict exists only for policy-checked attempts. `reconstruction.py` marks `CHECKED` only on an audit receipt; cached receipts are keyed by `VERIFIER_SHA256`, which binds the checker source (test `TestReceiptBinding`), so receipts from the old checker are not reused. `conditions.py` transport requires zero axioms and monomorphic targets (stricter; unchanged). `verify_statement_shape` is a recorded prefilter only. No bypass found. Result kinds map onto existing fields: kernel checked = `kernel_checked`/`statement_evidence`; policy checked = `policy_checked`; restricted = `specialized-agreement` + `restriction`; dependent reconstruction = `reconstruction_mode`; independently reconstructed = never issued; refused = `unresolved`/`rejected-*`/exit 11.

## Review repairs (PR #1827 review, 2026-12-29)

Each finding: what was checked, disposition, evidence. "PR head" means `552b5134`; the repro scripts ran the same input against both trees.

### F01 — axiom census authority (HIGH)

- **Checked:** which text the census was read from, whether a candidate can influence it, whether ambiguous output can promote, and whether the census is bound to the checked declaration.
- **Finding (real promotion at PR head):** `#print axioms` ran inside `namespace AlephIRCheck`, where Lean prints names relative to the namespace. An imported `axiom AlephIRCheck.propext : True` was displayed as `propext` and passed the policy. Repro (custom axiom used by the proof): PR head `proved-logical-iff, edge_promoted=True, axioms=['propext']`; repair `unresolved, rejected-unauthorized-axiom, axioms=['AlephIRCheck.propext']`. The same display effect made `decide +native` axioms print as `check6._native…`.
- **Other surfaces:** the textual census was matched anywhere in the log, so tactic output (`trace`, `run_tac logInfo`) could print census-shaped text. A fragment could also carry further commands without `#` or `;` (`@[command_elab …] def`, `macro_rules`, `elab_rules`), including ones that replace `#print axioms`, or `set_option debug.skipKernelTC true in`.
- **Repair:** (1) `Checked.lean` is compiled with `--json`; the census of `checkN` is the one information message on its own `#print axioms` line, which names `AlephIRCheck.checkN`. Census-shaped text on any other line, a missing or extra message, wrong severity or wrong name raises (nothing recorded). (2) The census commands run after `end AlephIRCheck`, name the theorem in full, under `set_option pp.fullNames true`. (3) A structured census, new `fm/lean/AlephIR/AxiomCensus.lean` (`lean --run`, `importModules`, `Lean.collectAxioms` over `Checked.olean`), must agree with the text as a set, else `RuntimeError`. Recorded axioms are the structured full names. (4) Fragments containing command-level or metaprogramming words (`_FRAGMENT_COMMAND_TOKENS`: `@[`, `set_option`, `macro`, `elab`, `run_tac`, `theorem`, `end`, …) are refused as malformed (`ValueError`), in addition to `#`, `;` and the existing forbidden tokens.
- **Trust assumptions (not independently authenticated):** the pinned Lean toolchain (kernel, elaborator, `collectAxioms`); the configured `imports`/`preamble`, which are operator configuration, not candidate input; and the axiom summaries stored in imported `.olean` files, which `collectAxioms` and `#print axioms` both read. A forged `.olean` is out of scope. The census is now taken from the environment, but it is still produced by the same Lean process family, not by an independent checker.
- **Deferred to Phase 02:** emitting the census from ExportIR with the rest of the declaration record, so a single export carries it. ExportIR is unchanged here.
- **Evidence:** `tests.test_verify_axiom_policy_phase01`, 17 tests OK (new: line binding, swapped lines, census-shaped candidate output, wrong severity, non-JSON log, 7 refused fragments, shadowed `AlephIRCheck.propext`, structured-census disagreement → `RuntimeError`, `axiom_census_method` recorded).

### F02 — universe permutation transport (HIGH)

- **Checked:** every reader of verify rows and `checked_edge`. Rows reach `index_evidence.add_checked_edge` (relation, contract, scope, substitution, …). The one production reader that projects checked edges onward is `pg_dag_bridge.export_staging_bundle`, which emitted `src_name -> dst_name` with `morphism_kind = relation` and nothing else. `query_checked_edges`/`get_checked_edge` have no production caller; `conditions.py` transport admits only monomorphic, zero-axiom targets.
- **Finding (real at PR head):** the row substitution held the level arguments but not the correspondence, and the bridge projected `A.W.{u,v} ↔ B.Wswap.{v,u}` as the plain morphism `A.W -proved-logical-iff-> B.Wswap`, which a reader takes as positional. Repro: PR head `morphisms: [('A.W','proved-logical-iff','B.Wswap')]`; repair `morphisms: [], refused: 1`.
- **Repair:** `universe_correspondence` (with `positions[p] = q`, replacing the ambiguous `left_to_right` map added earlier in this PR) is in the row and in its `substitution`, so it is stored with the edge and is part of its evidence key. `pg_dag_bridge.positional_refusal` refuses any edge whose correspondence is not identity, or whose two heads carry different level arguments; those go to `refused_morphisms` with a reason. No new transport machinery.
- **Evidence:** new `tests.test_universe_permutation_transport_phase01`, 5 tests OK, end to end (live `verify_pairs` → index → staging bundle). The positional statement `A.W.{u,v} α β ↔ B.Wswap.{u,v} α β` does not elaborate (`failed`, unresolved). The permutation edge is stored with its permutation and refused by the bridge; the identity control edge is projected.

### F03 — vacuity authority (MEDIUM)

- **Disposition:** every verdict and row carries `nonvacuity`: `detected-vacuous` (head `False`/`Empty`/`PEmpty`), `established-nonvacuous` (every binder type is a sort or a bare constant from a closed inhabited list: `Nat`, `Int`, `Bool`, `Unit`, `PUnit`, `True`, `String`; no binders counts), otherwise `nonvacuity-not-established`. No inhabitation procedure. Classes and promotion are unchanged, so valid empty-domain and conditional theorems are kept.
- **Evidence:** `tests.test_verify_universe_vacuity_phase01`, 4 tests OK (new `NONVAC_CASES`). `∀ x : Fin 0, A.F x ↔ B.F x` → `proved-logical-iff`, not established. `∀ h : Fin 0, …` and `∀ h : 0 = 1, …` → `conditional`, unconditional False, not established. `∀ x : Nat, …` and binder-free `A.P ↔ B.Pt` → established. `PEmpty` → detected.

### F04 — reconstruction metadata (MEDIUM)

- **Checked in Lean 4.35:** `Expr.eqv` (`==`) distinguishes `letE` `nonDep`, `mdata` maps, and `proj` structure and index; it ignores binder names and binder annotations. So the discarded `nonDep` field in `sameBinderInfo` was already compared by `genType == expected`: no soundness gap.
- **Repair:** `sameBinderInfo` now compares `nonDep` itself. The docstring gives the field table: exact (`==`); exact here (`binderInfo`, `nonDep`); up to renaming (universe parameters positionally, binder names alpha); deliberately excluded (binder names, `letE` names; proof terms are not compared at all). The contract is statement correspondence, not exact expression reconstruction; Phase 10 needs binder names and proof bodies.
- **Evidence:** `tests.test_reconstruct_audit_phase01`, 4 tests OK. New cases: `let`-statement regenerated with renaming (accepted), and a target with `nonDep = false` built directly as an `Expr` (Lean 4.35 elaborates a surface `let` in a statement with `nonDep = true`) against a generated `let` statement → refused, "differs from indexed target". This case pins existing behaviour; it would also pass at PR head.

### F05 — partition minimality (MEDIUM)

- **Repair:** new `checkPartition` built from the proved scans, and `checkPartition_iff`: `checkPartition … = true ↔ RefinesReport ∧ StableAll` over the partition's class labels (axioms: propext, Quot.sound). Every reported partition (`partition`, `refined_partition`) passes it before output, else `internal-error`. Output `partition_contract = {refines_report: true, stable_under_transitions: true, checked_by: "checkPartition (checkPartition_iff)", coarsest: "not-proved"}`. Docstrings no longer call `refinePartition` the coarsest refinement.
- **Three authorities:** proved acceptance (`decide_accepted_iff`); checked partition (`checkPartition_iff`); minimality, tested against the oracle (exhaustive n ≤ 3) but not proved.
- **Deferred:** a proof that `refinePartition` is the coarsest stable refinement. It is not small enough for this phase.
- **Evidence:** `tests.test_demand_check_phase01`, 9 tests OK (the exhaustive oracle test now also checks `partition_contract` on every case).

### Re-verification (review repairs)

| Command | Outcome |
|---|---|
| `lake build AlephIR aleph-demand-check` (`fm/lean`) | PASS; all `#print axioms` in DemandCheck ⊆ {propext, Quot.sound, Classical.choice} |
| `lean --run fm/lean/AlephIR/AxiomCensus.lean …` | runs (used by every live verify test) |
| `python3 -m unittest tests.test_verify_obstruction_refine tests.test_ir003_contract tests.test_ir003_index` | PASS, 83 |
| `python3 -m unittest tests.test_reconstruct_audit_phase01 tests.test_verify_axiom_policy_phase01 tests.test_verify_universe_vacuity_phase01 tests.test_demand_check_phase01 tests.test_universe_permutation_transport_phase01 tests.test_aleph_ir_v0` | PASS, 45 |
| `python3 -m unittest discover -s tests -t .` | 673 run: 4 FAIL + 5 ERROR, exactly the same 9 already failing on `main` (list below); nothing new; 18 skipped |
| `ruff check --select F` on the five changed verifier modules | 36 findings before and after (unused boilerplate imports already there); new and changed tests clean |
| Rust | no Rust file changed; not re-run |

## Verification commands and outcomes (initial implementation)

All from `omega_engine/alephir` with Lean 4.35.0 on `PATH` unless noted.

| Command | Outcome |
|---|---|
| `cargo test -j 2 --manifest-path src/alephir/Cargo.toml` (repo root) | PASS, 62 tests (start commit; no Rust file changed). `--offline` BLOCKED: no vendored registry |
| `lake build AlephIR aleph-demand-check` (`fm/lean`) | PASS |
| `python3 -m unittest tests.test_verify_obstruction_refine tests.test_ir003_contract` | PASS, 58 (baseline 58 PASS) |
| four `tests.test_*_phase01` modules | PASS, 25 |
| `python3 -m unittest discover -s tests -t .` | 659 run: 4 FAIL + 5 ERROR, all PRE-EXISTING FAILURE (same names fail on clean `main`), 18 skipped |
| `.claude/skills/governance-clean-arch/scripts/check_inward_dependencies.py` | PRE-EXISTING FAILURE (`omega_engine_woland` test); no `aleph_ir/domain` change |

Pre-existing failures: `test_all_fixtures_compile`, `test_astra_documents_and_baseline`, `test_second_wave_is_bounded_and_targeted`, `test_six_assignments_three_families`, `test_digests_match_raw_files`, `test_dv_r08_coda_consolidation_lean_targets_verified`, `test_toolchain_mismatch_flagged_not_promoted` (missing fixture file), import errors in `tests.test_rust_engine_parity` and `tests.test_store_compat_and_recovery`. Skips (NOT RUN): 11 for `ExportIR.lean not found` in `test_evaluate_adversarial`/`test_schemas_e2e` (test path resolution), 7 for absent local data or opt-in.

## Phase 02 handoff

- ExportIR should emit the per-declaration transitive axiom census in the same record, so one export carries it. Today `verify_replay` uses the line-bound full-name `#print axioms` text, cross-checked against `AxiomCensus.lean` (F01).
- Fix the `ExportIR.lean not found` path in `test_evaluate_adversarial`/`test_schemas_e2e` so their 11 IR checks run.
- Consumers of `elaborated_contract` and `checked_edge` must read `restriction`, `universe_correspondence` and `nonvacuity`; a consumer that cannot apply a non-identity correspondence must refuse it, as `pg_dag_bridge` now does. Reconstruction consumers should read `reconstruction_mode` and must not treat `CHECKED` as independent.

## Remaining trust assumptions

- Pinned Lean 4.35.0 toolchain (kernel, elaborator, `collectAxioms`), configured imports and preamble, and their `.olean` axiom summaries (F01).
- Vacuity: only detected or established as above. `nonvacuity-not-established` is the honest default (F03).
- Reconstruction: statement correspondence only; never independent (F04, D1).

## Deferred obligations

- Proof that `refinePartition` is the coarsest stable refinement (F05).
- Structured census inside ExportIR (F01, Phase 02).
- Vacuity beyond head matching; generality of conditional promotions (F03, D3).
