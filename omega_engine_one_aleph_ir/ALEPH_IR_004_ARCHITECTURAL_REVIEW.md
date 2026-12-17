# ALEPH-IR-004 architectural review

<!-- markdownlint-disable MD013 -->

AuthorityEffect: None. Reviewer named by the assignment: Astra 6.3. This note does not contact anyone and does not change mathematical sources.

Parent of this note: `9240345667bece267785b6fa34d9657fed1ff45a` (`9240345667`). Inventory, `omega_engine_one_aleph_ir/README.md`, `omega_engine_one_aleph_ir/receipts/cross_corpus_structural_compression.md`, and `omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean` were read at that parent. The `fm/lean` file listings below (190,773 under Math, 939 under Aleph, 349 under InformationTheory, 637 under AlgebraicTopology) and the `normal_forms/` listing were taken at `21b6efdd66993b50075b257423dddf1b4c21a66a` and were not repeated here. Counts that are not quoted from a receipt were taken by reading files or by that earlier listing. They are not a re-run of the pilot, the detector, or the test suite.

Companion notes: [implementation roadmap](ALEPH_IR_004_IMPLEMENTATION_ROADMAP.md), [compression experiments](ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md).

A result has force only on terms. Existing identifiers that say `admission` are left unchanged.

## What this revision contains

Aleph IR is a Python 3 pipeline under `omega_engine_one_aleph_ir/`, plus a Lean exporter and a small Rust crate. The package README describes seven stages. The code matches that split:

| Stage | Interface that exists | What it does not do |
| --- | --- | --- |
| Inventory | `Inventory.scan` in `omega_engine_one_aleph_ir/aleph_ir/inventory.py` | It does not read `.olean` files, and `package` is not a module prefix |
| Typed IR | `ExportIR.record` / `ExportIR.scan` in `omega_engine_one_aleph_ir/lean/ExportIR.lean`; `DeclRecord` and `Interner` in `omega_engine_one_aleph_ir/aleph_ir/ir.py` | Proof bodies are omitted unless `--include-proofs`; the CLI discards the export count |
| Detection | `detect_all` in `omega_engine_one_aleph_ir/aleph_ir/detect.py` | Output is JSON. It does not call `index.add_law_candidate` |
| Verification | `verify_pairs` in `omega_engine_one_aleph_ir/aleph_ir/verify.py` | One clean recompile covers the whole survivor batch |
| Obstruction and refinement | `find_obstructions`, `refine_partition` | Finite carriers supplied by the caller, not the Lean corpus |
| SQLite | schema version 4 in `omega_engine_one_aleph_ir/aleph_ir/index.py` | No subterm posting list. Older schema versions are refused, not migrated |
| Evaluation | four methods in `omega_engine_one_aleph_ir/aleph_ir/evaluate.py` | Pilot ground truth only, as the status note already says |

The Rust crate `src/aleph/ir` (`aleph-ir` 0.1.0) implements `Component`, `ModulePath`, `display`, `parent`, `stable`, and the five-path witness. Its module comment says it does not score an MDL proxy and does not read Mathlib. The matching Python is `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py`. That pair is not a detector, an exporter, or a normal-form checker.

Normal-form contracts live in `normal_forms/` and are loaded by `code/rust/checks/normal_forms/contracts/catalog.rs` (`validate_contract`, `load_contract`). Those contracts are not produced by `detect.py`.

## Assignment measurements checked against opened files

The assignment's section 1 table is a prior read-only review. Rows that match a file opened at this revision are marked as repository-reported. Rows that do not appear in the opened Aleph IR files are not repeated as measurements.

| Assignment figure | At this revision |
| --- | --- |
| 39 pilot files | Repository-reported in two documents that do not use the same sentence. `IMPLEMENTATION_STATUS.md` lines 31-36: the heading is "Pilot reproduction (39 files)" and the text says "39/39 files compile under 4.35.0". The design note `Aleph_IR_NF.md` line 11 says it compiled 32 Aleph files and seven Math files; the table at lines 15-16 lists Files compiled as 32 and 7. The status file does not state that split |
| 29 candidate pairs | Repository-reported. Design note lines 21-27 and status lines 43-44. Not re-counted here |
| 12 definitional equalities, 7 missed by body matching | Repository-reported. `omega_engine_one_aleph_ir/pilot/Aleph_IR_NF.md` lines 23-24: "Same body tree and `rfl`" count 5, "Different body trees and `rfl`" count 7. Line 29: the 12 successful equalities were recompiled separately, all 12 report zero axiom dependencies, and body matching alone would miss seven of these direct equalities. The pointwise row (line 25, count 1) is outside those 12 |
| 42/42 pilot law patterns | Repository-reported. Design note line 77: 18 classifier shapes, 15 round trips, seven readout invariances, one strict idempotence, one binary transport. Status lines 76-78: the later detector run recovered those 42 and also reported 124 law hits |
| 124 expanded law candidates | Repository-reported by the status note only. This review did not run `detect.py` |
| 1,532 declarations, 315 type-bucket pairs, 77 law candidates | Repository-reported in `omega_engine_one_aleph_ir/receipts/cross_corpus_structural_compression.md`. That file names revision `1cf5bafb2f8f5910885ec362880c7edfb8edf11e`, toolchain `leanprover/lean4:v4.33.0`, and classification MEASURED. Lines 51-62: ExportIR emitted 1,532 records; detect reported 315 candidate pairs, 0 omitted, `incomplete` false, and 77 law hits, each with confidence `syntactic-lead`. This review did not re-run that export or that detect |
| 382 normal-form directory entries | Not this tree. A file listing of `normal_forms/` returned 396 files: 131 `.svg`, 130 `.yaml`, 124 `.md`, 6 `.json`, 3 `.sql`, 2 `.jpg`. `normal_forms/index.yaml` has 122 bullets matching `nf.`. One id is repeated: `nf.cohomology.acnf` at line 49 under `draft` and at line 127 under `deprecated`. The `active` list is 32 bullets, lines 4-35. No uniqueness pass beyond that repeat was run |
| 193 passed, 3 skipped | Repository-reported by `omega_engine_one_aleph_ir/CLAIM_LEDGER.md` line 10: "The 196-test suite has 193 passes and three explicit missing-pilot skips." The same status file also reports other suites (lines 24 and 69: 133 tests, and 88 OK). Those are different sentences. They are not one result |

`omega_engine_one_aleph_ir/receipts/cross_corpus_structural_compression.md` is the receipt named by the assignment. Its own header pins revision `1cf5bafb2f8f5910885ec362880c7edfb8edf11e`, which is not `9240345667`. The inventory table in that file is a separate measurement from the file listings in this note.

## The 315-candidate replay, only as this repository records it

The receipt records the run. Lines 64-66: `aleph_ir.verify` generated 315 `rfl` attempts and exited 1. The trial log attributes definitional failure to 54 lines. The clean recompile of the other 261 attempts aborted, so the verifier wrote no classified receipt. This note does not re-run it and does not invent classifications for those pairs.

What the code does record is the failure mode of `verify_pairs`. After `Trial.lean`, survivors are written to one `Checked.lean`. If that process returns non-zero, the function raises `RuntimeError`. The message starts "clean recompile of survivors failed; no positive evidence recorded" and then appends the first 1000 characters of the Lean log (`omega_engine_one_aleph_ir/aleph_ir/verify.py` lines 1796-1802). That path does not return a `VerifyResult`. A failed proof attempt inside a batch that does compile is data: the pair stays `unresolved` (docstring lines 54-56 and 1719-1722). Those are two different outcomes. Neither is evidence that a 315-pair batch was the input.

The local regression the status note does record is the 29-pair pilot adjudication, byte-compared, not a 315-pair replay (`IMPLEMENTATION_STATUS.md` lines 43-46; `CLAIM_LEDGER.md` IR-01).

## Quadratic `bucket_pairs` and the other materializations

`bucket_pairs` is `omega_engine_one_aleph_ir/aleph_ir/detect.py` lines 789-894. The assignment's span 789-899 includes the blank lines and the law-pattern comment that follow the function. The function itself ends at line 894.

For each type-key group of size at least 2, the function builds every unordered pair that survives the mode filter, then sorts, then truncates:

- Lines 843-844: `itertools.combinations` over the group.
- Lines 846-849: `cross` drops same-group pairs; `within` drops different-group pairs; `all` keeps both.
- Lines 851-872: each surviving pair becomes a `CandidatePair`, including `name_similarity` (`difflib.SequenceMatcher`, lines 716-723).
- Lines 873-878: sort the whole list, then slice to `max_pairs_per_bucket`.

`BucketStats` records `total_pairs`, `emitted_pairs`, `omitted_pairs`, and `incomplete` (lines 772-786, 874-881). The test `test_hot_bucket_cutoff_recorded` (`omega_engine_one_aleph_ir/tests/test_detect.py` lines 338-352) uses 4 Aleph and 4 Math definitions of one type and `max_pairs_per_bucket=3`. It expects `total_pairs == 16`, `emitted_pairs == 3`, `omitted_pairs == 13`. Sixteen is the cross product 4×4, not `C(8, 2)`. The output cap does not stop the combinations loop. `CLAIM_LEDGER.md` IR-06 says the same thing: the flag is an emission bound, not a computational bound.

A single group of `n` declarations in mode `all` therefore constructs `n(n-1)/2` pair objects before any cutoff. Mode `cross` constructs fewer when the group is mixed. The assignment's table (4,950 at 100, and so on) is that all-pairs count. It is not a measured runtime of this revision.

Other corpus-facing paths, each different from that loop:

| Path | Lines | What is materialized | What is not |
| --- | --- | --- | --- |
| `subterm_candidate_pairs` | `detect.py` 620-660 | Combinations over each rare-subterm posting (`df` from 2 through `max_df`, default 4) go into `pair_shared` before the type filter (lines 630-632), at most `C(max_df, 2)` per posting. The default `require_different_type=True` (lines 620-621) skips a same-type pair before append (lines 640-641). Sort (lines 650-652) and the `max_pairs` cut (lines 653-656) see only the different-type remainder, which is what the default emits | Same-type sharing pairs are dropped before the sort and the cut. This path is not every pair in a type bucket. The different-type list is still built before `max_pairs` |
| `_shared_rare_by_record` inside `bucket_pairs` | 826-827, defined at 594-600 | A subterm index of every eligible body before any pair is scored | Not limited by `max_pairs_per_bucket` |
| `exact_matches` | 695-713 | Groups whose full key (universe count, type tree, body tree) agrees after a hash bucket and a full-key partition | Not an all-pairs scan. Agreement is checked against the first member of the group |
| `detect_laws` join | 1324-1332 | Each classification hit against each representative step | Quadratic in hits and steps, not in declarations. Join still requires `_step_joins_classifier` |
| `method_name_search` | `evaluate.py` 359-365 | For each query, a score against every `_cross` eligible definition (lines 360-365) | Quadratic only if the caller passes a query list as large as the pool. The pilot evaluation does not say that it did |
| `method_typed_law` | `evaluate.py` 420-431 | Walks every `_cross` definition (line 423). Appends a score only when the role intersection is nonempty (lines 423-426) | A cross definition with an empty role intersection is visited and left unrecorded |
| `method_normalized_tree` | `evaluate.py` 375-391 | One index from full tree key to names | Not an all-pairs loop |
| `find_obstructions` | `obstruction.py` 163-170 and 205-208 | All unordered pairs with equal report, and a full carrier×carrier table when a composition map is supplied | The scope string (lines 327-331) limits a pass to that carrier. It is not a Lean-corpus scan |
| `Inventory._closure_report` | `inventory.py` 426-467 | Fingerprint, certificate, and status for the transitive import walk | The loop stops once `len(seen)` reaches 100,000 (line 438). If the frontier remains, line 462 appends `truncated`, and lines 465-466 return status `incomplete` with an empty certificate. `_closure_digest` (lines 476-478) returns only the fingerprint |
| `stable_class_count` | `src/aleph/ir/src/lib.rs` 104-129 and `component_boundary.py` 54-67 | All pairs of the supplied path list | The checked witness has five paths (`lib.rs` lines 65-76). The function itself has no corpus cap |

`query_declarations` is already keyset-paginated (`index.py` lines 519-534): filters are `type_key`, `skeleton_key`, and `module`, with `LIMIT` at most 10,000. There is no index from a subterm key, a dependency fingerprint, or a law-profile key to declaration ids. That sentence is an observation of schema version 4. `deps_type` is already a sorted field on `DeclRecord` (`ir.py` line 34); `to_json` is `asdict` (lines 44-45), and `ingest_records` stores that dict in `declaration.record_json` (`index.py` line 463). The observation is not a request to add a fingerprint index. `law_candidate` stores `law_kind` and `detail_json` (lines 107-113) only when a caller invokes `add_law_candidate`. `detect.py` has no such call.

## Other limits that later slices have to name

These are separate. None of them is the pair loop.

**Package is not an identity.** An import is `resolved` only when exactly one discovered `.lean` path has that `canon_module` (`inventory.py` lines 48-51 and `_import_status` lines 310-316). More than one path is `ambiguous`. The `resolution_counts` docstring says `package` is not consulted and a unique path suffix is not a hit (lines 329-333). The README states the same rule, including that ambiguous, external, missing, and unsupported imports leave `closure_certificate` empty (`omega_engine_one_aleph_ir/README.md` lines 141-148). `group_of` splits file and module text on `[/.]` (`detect.py` lines 163-177), so it is not that canonical key either.

**One root, one inventory database.** The module docstring says not to share one DB across roots (`inventory.py` lines 34-39). Pass 1 reads every file under the root into the temp `discovery` table before `batch` applies (lines 10-17 and `_discover` lines 388-424). `batch` bounds only pass 3.

**Toolchain fields stay distinct.** Pinned and checked toolchains are separate. The module docstring says a mismatch classifies the source unsupported (`inventory.py` lines 6-7). Lines 573-574 only bind `toolchain_mismatch`. The assignment `classification="unsupported"` is lines 747-748, and that branch also fires when the path does not end in `.lean`. The implementation status says verification of this package was run under Lean 4.35.0 and that the 4.33.0 pilot was not re-executed (`IMPLEMENTATION_STATUS.md` lines 28-29). The design note records the root pin 4.33.0 and the nested Math package pin 4.34.1 (`Aleph_IR_NF.md` line 68). `fm/lean/Math/README.md` line 23 still says the nested toolchain pins Lean 4.34.1. A 4.35.0 check is not a 4.33.0 check and not a 4.34.1 check.

**`.olean` reuse is a caller obligation.** `ExportIR.scan` calls `readModuleData` on the paths it is given (lines 145-154). The file header says not to mix `.olean` versions (lines 21-22). Inventory does not store an artifact path. `scan` stops at `maxDecls` (default 100,000, lines 90-96 and 148-150). `main` discards the returned count (lines 203-204), so a truncated JSONL stream is not marked in the output.

**Theorem bodies are off by default.** `ExportIR.record` emits a theorem body only when `includeProofs` is set (`omega_engine_one_aleph_ir/lean/ExportIR.lean` line 110). The active-row identity in `omega_engine_one_aleph_ir/aleph_ir/index.py` lines 101-103 is `module`, `name`, `owner`, `exact_key`, `COALESCE(module_build_id, 0)`, and `evidence_version`, restricted to rows with `stale=0` and `superseded_by IS NULL`. `exact_key` hashes universe count, type tree, and body tree (`ir.py` lines 59-61). A theorem exported without a body does not carry its proof in that key.

**Hashes do not establish agreement.** `key_hash` is labeled an index hash (`detect.py` lines 201-203). `structural_agreement` compares universe counts and canonical trees (lines 667-676). `NodeKeyCollision` is raised when a stored content key disagrees with structure (`index.py` lines 142-148). `exact_matches` still asserts full agreement inside a hash bucket (lines 705-709).

**Law hits are syntactic leads.** `LAWS` has eight names (lines 53-62). `CONFIDENCE` is `"syntactic-lead"` (line 51). Five of the eight have pilot role names; `representative`, `transformation_descent`, and `certificate_validation` have none (`PILOT_ROLE`, lines 64-70). `joined_profiles` groups by `(subject_operation, substitution_signature)` and does not merge distinct relations (lines 1396-1414). `IncompatibleJoin` refuses different operations, substitution signatures, or relations (lines 1361-1372). The status note says: "Parameter signatures compare raw de Bruijn indices: conservative join refusal, no false merges, some true joins refused" (`IMPLEMENTATION_STATUS.md` lines 121-122). `shift_vars` (`detect.py` lines 1153-1172) shifts free de Bruijn indices and leaves bound indices in place, as its docstring says. That function is a separate code fact. Lines 121-122 do not describe a shifted comparison. They do say that some of the refused joins are true.

**Verification classes are not one relation.** `CLASSES` lists ten strings (`verify.py` lines 109-119). `SCOPES` lists seven (`lines 123-131`). `schemas.CLASS_TO_EVIDENCE` maps both `exact-structural` and `kernel-definitional` to coarse `RFL`, and maps `conditional`, `proved-propositional`, `specialized-agreement`, and `vacuous-no-promotion` to `UNRESOLVED` (`schemas.py` lines 95-113). A coarse `RFL` row is therefore not a statement that the bodies matched. `sorryAx` in the axiom audit demotes a survivor to `rejected-sorryAx` (verify.py lines 1806-1809). The comment there calls that survivor an admitted proof that is not evidence. Other axioms are recorded and are not claimed to be necessary (docstring lines 59-61).

**`quot` is compiled and unexercised.** Status line 126 says the `ExportIR` `quot` branch compiles and is unexercised. Line 127 is a separate sentence about the closure digest. The branch is `ExportIR.lean` line 129, which emits kind `"quot"` through `quotKind` (lines 87-88). This review did not exercise that branch.

**Corpus size in this worktree, two different sentences.** `fm/lean/Math/README.md` line 7 says that across all 189,504 sources, every import that previously resolved inside the collection still reaches its corresponding file. The same line's previous sentence is an import-update count. A listing of `*.lean` under `fm/lean/Math` at this revision returned 190,773 files, and under `fm/lean/Aleph` 939 files. Those are not the same count: one is a sentence about a past import update, the other is a file listing. Neither is a count of declarations, and neither was fed to `Inventory.scan` for this review. `InformationTheory` listed 349 `.lean` files and `AlgebraicTopology` 637. The samples actually opened are named in the experiments note.

**LLR is a separate checker.** `omega_engine_one_aleph_ir/llr/README.md` keeps the last-literal audit independent of generic detection. Historical receipts stay at their recorded toolchain. The status note says the reference sweep covers 7,381 row inputs and that this is finite Python evidence (`IMPLEMENTATION_STATUS.md` lines 111-114). That sentence is not a compression ratio for the Lean corpus.

**`FiniteLiftObstruction` is a one-triangle witness.** `omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean` lines 1-6 say it restates the integer reading of `FiniteCochain.non_trivial_circulation_not_coboundary`: each edge has a local potential, and no one vertex potential reproduces all three edges. `localLift` (line 8) is `(0, edge)`. `circulation_has_no_global_potential` (lines 21-22) is `¬ ∃ v0 v1 v2, reproduces v0 v1 v2 1 1 1`. `residual_of_circulation` (lines 38-39) is `residual 1 1 1 = 3`. The file does not import Mathlib. `omega_engine_one_aleph_ir/bridge/finite_lift_obstruction.py` lines 1-12 are a separate integer checker for the same triangle and import `lift_forget.fiber_of_report`. `omega_engine_one_aleph_ir/aleph_ir/lift_forget.py` remains the fiber API. The Lean file is not that API.

## Five compression levels, as a proposed organization

C0-C4 are not names in `detect.py`, `verify.py`, the claim ledger, or the normal-form index. They are the assignment's proposed organization for this review. Nothing below promotes a level to a requirement.

| Level | Proposed reading | Nearest existing behavior | It does not already mean |
| --- | --- | --- | --- |
| C0 | Identical expression subtrees | `Interner.intern` / `node_content_key` (`ir.py` lines 113-155) and `expr_node` (`index.py` lines 84-87) | A measured compression ratio. No opened receipt reports `len(Interner)` against source size |
| C1 | Normalized structural equivalence | Export trees erase binder names and number universe parameters (ExportIR.lean lines 18-20). `exact_matches` groups on universe count plus those trees | A further alpha-pass. `canonical` (detect.py lines 184-192) tuple-izes the exported tree; it does not rename binders |
| C2 | Kernel-checked definitional equality | In the generated-`rfl` branch, after the shape guard at `verify.py` line 1070, `same_body` (lines 1076-1081) requires a list `body_tree`, equal body trees, equal `type_tree` values, and equal `len(level_params)`. The class is `exact-structural` when that holds and `kernel-definitional` otherwise (lines 1082-1086). The docstring at lines 22-23 is the shorter wording: "same body tree" and "`rfl` with different/unknown body trees" | Inequivalence. A failed `rfl` is `unresolved`. Equal bodies with different type trees, or with different universe-parameter counts, take the `kernel-definitional` class |
| C3 | Proved equivalence, conditional equivalence, or transport | `proved-logical-iff`, `conditional`, `proved-propositional`, each with a scope. Conditional promotion does not set the unconditional edge (PR #1274 note, `PR1274_EVALUATION.md` lines 13-15) | One relation. Transport is not a class name in `CLASSES` |
| C4 | Shared generators, laws, and normal forms | Eight syntactic law patterns, plus the separate `smplx.nf.contract.v0` catalogue | A discovered generator. A law hit does not satisfy a contract. The catalogue is not a second Aleph IR |

### What each proposed level would preserve, erase, and still allow

These rows are proposals for how a later certificate would have to be read. They are not theorems.

**C0.** Preserves the exported subtree, including de Bruijn indices that are inside it. Erases nothing mathematical; it only shares storage of equal trees. Admissible operations are whatever the original declarations admit. A refuting witness is two nodes with equal `node_content_key` and different reconstructed trees. That is the situation `NodeKeyCollision` already refuses.

**C1.** Preserves the exported type and body and the universe count. Erases binder names and binder metadata that the exporter already moved to `type_binders` / `body_binders`. A declaration whose only difference is a binder name can share a group; a declaration whose de Bruijn structure differs cannot. A refuting witness is two grouped records for which `structural_agreement` is not `same_type` and `same_body`. `exact_matches` already asserts the positive direction against the first element. The converse, that every mathematical definitional equality is in some group, is false on the pilot's own report. `omega_engine_one_aleph_ir/pilot/Aleph_IR_NF.md` lines 23-24 count 5 same-body `rfl` successes and 7 different-body `rfl` successes. Line 29 says those 12 successful equalities were recompiled and that body matching alone would miss seven of them. Those sentences cover those twelve checks.

**C2.** Preserves a replayed `Eq` between the two declarations in the recorded environment, plus the axiom audit. Erases syntactic differences only when the kernel accepts `rfl`. Still admissible: any use that the kernel's definitional equality permits for those two expressions in that environment. The README says a direct equality does not authorize deleting a source (`README.md` lines 136-137). A refuting witness is a replay in the named environment whose `rfl` fails, or a `sorryAx` audit, or a toolchain / environment mismatch. Failure is unresolved, not a proof of difference.

**C3.** Preserves the proved statement, its hypotheses, its scope, and its axiom audit. Erases nothing that the statement did not quantify. A conditional edge does not license the unconditional statement. A refuting witness is a pair that meets the hypotheses on one side and fails the consequent, or a vacuous hypothesis (`False` / `Empty`) that the verifier already refuses to promote (verify.py lines 44-45). Specializing arguments is `specialized-agreement` and is not promotion.

**C4.** Would preserve a named carrier, a named operation vocabulary, the parameters `θ`, the certificates, and the residuals. It would erase only structure the certificate says is erased, on the terms the certificate names. Admissible operations are those the certificate still interprets. A refuting witness is a declaration in the collection that is not recovered by `Interpret(G, θ)` on those terms, or a residual the certificate dropped. No such certificate is implemented. The formula

`CR = Cost(L) / (Cost(G) + Cost(Θ) + Cost(certificates) + Cost(residuals))`

is the assignment's proposed measure. No function in `aleph_ir` computes it. Sharing an `expr_node` without counting the interner, the adapters, and the residuals would not be this measure.

Dictionaries, adapters, certificates, and residuals are the denominator, not free side tables. The LLR README already separates a dictionary from the word it decodes: `structural_iff_decode_normalize` requires bounded indices, distinct dictionary entries, full coverage, and increasing labels (`llr/README.md` lines 51-54). A shorter word with a larger dictionary is not, by itself, a C4 compression.

## What is preserved by the current pipeline

Original sources are not rewritten. Index invalidation marks rows stale and keeps them (`index.py` lines 40-44). Inventory deletion reconciliation marks absent paths `missing` rather than dropping the last digest (`inventory.py` lines 23-25). Counterexamples are a table, keyed with the witness and the scope (lines 131-139). `lift_forget.ForgetDecision` keeps a separating word when forget is refused, and `FiberClassification` keeps an obstruction when the fiber is `multiple` (`lift_forget.py` lines 91-127).

## Explicit non-claims

- No corpus-scale recall, prevalence, or runtime. Design note line 11 says the pilot it describes is unsuitable for estimating corpus prevalence or global recall. Design note line 87 says no full-corpus performance or recall claim is made there. Status lines 132-135 are a different sentence: a proposed bounded inventory dry run, with a missing artifact left unverified.
- The 2,415 and 2,414 record counts are repository-reported compiler-export counts for that pilot, not a census of `fm/lean`.
- `component_boundary` parity between Python and Rust is a five-path check. It is not parity of detection or verification.
- Contract `verification_status` is a field on a YAML document. It is not a Lean replay of that document. The three families are opened in the roadmap; their statuses differ.
