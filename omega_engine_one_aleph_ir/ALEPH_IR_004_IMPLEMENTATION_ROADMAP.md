# ALEPH-IR-004 implementation roadmap

<!-- markdownlint-disable MD013 -->

AuthorityEffect: None. This is a proposal for Astra 6.3. It does not implement the slices, add a database, or start a corpus build.

Parent of this note: `9240345667bece267785b6fa34d9657fed1ff45a`. Observations cited here are the ones in the [architectural review](ALEPH_IR_004_ARCHITECTURAL_REVIEW.md). Experiments are specified in the [compression experiments](ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md).

The eight slices follow the assignment's proposed order. They are not existing Aleph requirements. Each one extends an interface that is already in the tree. A result has force only on terms. Do not rename `admission` identifiers.

Python in `omega_engine_one_aleph_ir/aleph_ir/` remains the reference for inventory, IR, detection, verification, obstruction, and refinement until a production alternative is run on the same fixtures and returns the same classifications. Rust `src/aleph/ir` remains the component-boundary check. Rust `code/rust/checks/normal_forms` remains the contract checker. Lean remains the kernel replay and the mathematical sources. None of those three replaces the other two in these slices.

## Staged gates

Do not require a successful full-corpus Lake build. `ExportIR.scan` (`omega_engine_one_aleph_ir/lean/ExportIR.lean` lines 145-154) calls `readModuleData` on the path it is given and stops when the emitted count reaches `maxDecls`. It does not test the Lean version, search for an artifact, or skip a missing file. "Trusted, same-version .olean shards only" is the header at lines 3-4, a caller obligation. Lines 21-22 say not to mix `.olean` versions. Slice 2 is the change that compares a version string before reuse. A missing artifact stays unverified (`omega_engine_one_aleph_ir/pilot/Aleph_IR_NF.md` line 69), and that rule stays.

The file listing used only as a size check, not as an ingestion: 190,773 `*.lean` files under `fm/lean/Math` and 939 under `fm/lean/Aleph`. The Math README's 189,504 figure is a different sentence (`fm/lean/Math/README.md` line 7). Gates use source-file counts the inventory walk actually records.

| Stage | Source files the walk records | Acceptance before the next stage | Not required |
| --- | ---: | --- | --- |
| S0 | about 100 | Resume twice with the same revision, package, and toolchains: the second pass reprocesses nothing whose resume key matches. Unresolved imports are listed, not guessed. No `lake build` | Detection, verification |
| S1 | about 1,000 | Closure digest either covers the discovered importers or returns an explicit incomplete flag. Duplicate `module_canon` values are listed with their packages. Extraction is attempted only for rows whose `.olean` toolchain matches the checked toolchain | A Math-package Lake build |
| S2 | about 10,000 | Candidate generation on the extracted subset emits a budget and an omitted count without allocating one pair object per unordered pair in the largest type bucket | Classifying every candidate |
| S3 | about 50,000 | Inventory and extraction resume after a killed process. A resume-key mismatch, including a closure-digest change from a dependency source, sets classified and verified back to unset and marks that module's `checked_edge` rows stale. The module row then reads as unverified until a later step sets verified again. One verification batch can fail its clean recompile without discarding sibling batch rows | A single `Checked.lean` for the whole stage |
| S4 | about 200,000 | Same gates as S3 on a bounded shard schedule, plus a written omitted-work record for every shard not extracted. A closure that stops at the 100,000-name ceiling must stay `incomplete`, with the `truncated` marker `_closure_report` already appends | Full elaboration of every file |

"About" means the walk's recorded file count is within 10 percent of the target, or the stage states the shorter count and why the tree ended. A short tree is not success at the next stage.

Memory for the walk is the existing inventory design. `inventory.py` lines 1-4 keep one file in memory at a time and keep state in SQLite. Lines 10-17 walk the whole root on pass 1, and `batch` does not limit discovery. Verification stays on the batch cap of 20 pairs in slice 2. Disk and CPU budgets for S0-S4 are supplied by the caller. This roadmap sets no numeric default for either budget. When a budget is hit, stop that shard, write the omitted-work record, and leave the stage unpassed. SQLite size and wall time recorded in slice 8 are measurements of a finished run. They are not this stopping budget.

## Language boundary

| Work | Reference | May not |
| --- | --- | --- |
| Walk, resume, closure, JSONL, candidate generation, law patterns, pair classification | Python modules named in each slice | Change Lean sources to make a shard compile |
| Module-path quoting | Python `component_boundary` and Rust `aleph_ir`, already required to agree on the five-path witness | Become the module identity. `canon_module` stays the lookup key (`inventory.py` lines 161-166) |
| Contract documents | Existing YAML under `normal_forms/`, checked by `validate_contract` (`code/rust/checks/normal_forms/contracts/catalog.rs` lines 35-59) | A new catalogue or a new schema id |
| Definitional equality, axiom audit, elaborated proposition | `verify_pairs` driving Lean, then `ExportIR.envQuery` | A hash, a law hit, or a contract field |
| Production detector | Nothing, until slice 8 shows parity on the Python fixtures | A Rust port of `bucket_pairs` ahead of that gate |

## Slice 1 - Package-qualified inventory and an explicit closure bound

**Extends.** `Inventory.scan`, `resolution_counts`, `_closure_digest`, `canon_module` (`omega_engine_one_aleph_ir/aleph_ir/inventory.py`). Tests in `omega_engine_one_aleph_ir/tests/test_ir003_inventory.py`, including `test_every_resume_key_component_invalidates_at_batch0` and `test_different_root_absent_records_out_of_scope`.

**Observed limit.** `package` is resume-key metadata and is not consulted when an import is classified (`inventory.py` lines 45-51 and `resolution_counts` lines 329-333). Two discovered paths with one `module_canon` are `ambiguous` (`_closure_report` lines 453-456). The closure walk still stops at 100,000 seen names (lines 438-462). If the frontier remains, the report appends `truncated`, returns status `incomplete`, and returns an empty certificate. `_closure_digest` returns only the fingerprint (lines 476-478). `group_of` is a different splitter (`detect.py` lines 163-177).

**Change.** Keep one SQLite inventory database per root, as the docstring requires. Do not add a second package field: lines 53-56 already include package in the resume key. When two paths share `module_canon`, keep both paths on the edge. Do not choose one by path order, and do not use `package` to turn `ambiguous` into `resolved` in this slice. Keep the existing `truncated` marker and `closure_status=incomplete` when the ceiling stops the walk. Store the ceiling next to that marker so a caller that reads only `_closure_digest` can see the stop. Do not raise the ceiling in this slice.

**Mathematical obligation.** None. This slice does not state an import theorem. An unresolved import remains an unresolved name.

**Tests.** Two synthetic files with the same `canon_module` stay `ambiguous`, and both paths are recorded on the edge. A fixture whose import is outside the discovery set stays `external` or `missing`, as `_import_status` already returns. A fixture that forces the seen-set ceiling stores `truncated` and does not compare its fingerprint with a complete certificate of the same edges. Existing deletion and toolchain tests stay green.

**Performance.** S0 on a 100-file shard: two scans, no Lake. Record wall time, file count, resolved edges, unresolved edges, and duplicate module identities from `resolution_counts`.

**Depends on.** Nothing.

**Non-claims.** Not cross-package elaboration. Not a proof that Lean would resolve the same import. Not a scan of all 190,773 Math files.

## Slice 2 - Bounded extraction states and recoverable replay batches

**Extends.** `ExportIR.scan` / `envQuery`; `Inventory.mark`; `upsert_module_build` and `ingest_records` (`index.py` lines 353-470); `verify_pairs` (`verify.py` lines 1713-1802).

**Observed limit.** `SourceRecord` stores `closure_status` and `closure_certificate` (lines 91-92) and `compile_status` and `extraction_status` (lines 93-94). There is no stored distinction among inventoried, elaborated, extracted, classified, and verified. `closure_status` is `complete` or `incomplete`. It is not one of those five. `main` drops the export count, so a `maxDecls` cut is silent (ExportIR.lean lines 148-154 and 203-204). `verify_pairs` raises on one failed clean recompile and returns no rows. The receipt records that the 315-candidate verify exited 1 and wrote no classified receipt. This slice does not invent that classification.

**Change.** On the success path, record five statuses on the module row, each advanced only by the step that produced it:

- inventoried: pass 3 classified the source `ok` or `unsupported`
- extracted: `ExportIR.scan` wrote JSONL and the printed count equals the rows ingested, or an explicit `truncated_at` is stored
- elaborated: a row whose type tree came from `envQuery` or from `readModuleData`, not from a hand-written JSON object
- classified: a later slice wrote law candidates; this slice leaves it unset
- verified: a `checked_edge` exists for that declaration; this slice does not require one

Reuse a `.olean` only when its Lean version string equals the row's checked toolchain and the source sha256 still matches. `ExportIR.scan` itself does not perform that comparison (`omega_engine_one_aleph_ir/lean/ExportIR.lean` lines 145-154 read the given path and stop at `maxDecls`). The same-version sentence is the file header (lines 3-4). Otherwise leave extraction `not_attempted`. Do not call `lake`.

On a resume-key mismatch, pass 2 already demotes classification to `unscanned`, sets `stale=True` (`inventory.py` docstring lines 18-22; the stores are lines 655-656), and sets `compile_status` and `extraction_status` to `not_attempted` (lines 657-658). The same store clears `closure_certificate` and sets `closure_status` to `incomplete` (lines 659-660). The resume key includes `import_closure_digest` (lines 53-56). A dependency source change changes importers' closure digests and is one of those mismatches (lines 57-59). Classified and verified are new, so that reset does not cover them until this slice adds them. On the same mismatch, set classified and verified back to unset, and mark any `checked_edge` for that module stale. A stale module row must read as unverified. Inventory today does not touch the index (lines 61-63); writing that stale mark is part of this slice. The forward-only rule above is the success path only.

Split `verify_pairs` so each batch writes its own `Trial.lean` and `Checked.lean` under a batch id. A non-zero clean recompile stores that batch as `clean_recompile_failed` and does not raise away the other batches' rows. Inside a batch, keep today's rule: a failed `rfl` is `unresolved`, and `sorryAx` is not promotion.

The local corpus for the batch fixture is the pilot's 29 repository-reported pairs, read from `omega_engine_one_aleph_ir/pilot/evidence/`, not a reconstructed 315.

**Mathematical obligation.** A batch row promotes an edge only under the existing elaborated-contract rules (`verify.py` lines 29-56). No new relation.

**Tests.** Extend `omega_engine_one_aleph_ir/tests/test_verify_obstruction_refine.py` and `test_ir003_contract.py`. One batch whose `Checked.lean` is forced to fail must leave a sibling batch's unresolved row readable. A theorem exported without `--include-proofs` must not be marked elaborated-as-proof. A fixture whose import-closure digest changes must leave classified and verified unset and must mark that module's checked edges stale. Toolchain mismatch stays the existing fixture `omega_engine_one_aleph_ir/tests/fixtures/toolchain_mismatch.lean`.

**Performance.** S1: extract only those of the 1,000 inventoried files that have a matching `.olean`. Record extracted, skipped-no-artifact, and truncated counts. A verification batch size cap of 20 pairs, matching the order of the pilot's 29, not a new universal constant. Wall time per batch is recorded; no threshold is copied from a run this review did not execute.

**Depends on.** Slice 1 for the module row it updates.

**Non-claims.** Not a recovery of the assignment's 315-pair run. Not environment-compatible evidence: `env_digest` stays a partial replay fingerprint (`verify.py` lines 77-89). Not proof-body extraction.

## Slice 3 - Candidate indexes that do not build every bucket pair

**Extends.** `exact_matches`, `bucket_pairs`, `subterm_index`, `subterm_candidate_pairs`. Persistent side: new tables in the same SQLite file, which forces `SCHEMA_VERSION` forward. `init_db` refuses any other version and tells the caller to recreate (`index.py` lines 52-62 and 168-178). There is no second database.

**Observed limit.** `bucket_pairs` builds the pair list before the cutoff (review). `query_declarations` can filter by `type_key` and `skeleton_key` but not by a subterm. `deps_type` is already a sorted field on `DeclRecord` (`ir.py` line 34) and already travels in `declaration.record_json` (`to_json` is `asdict`, lines 44-45; `ingest_records` writes it at `index.py` line 463). No opened path walks dependency pairs or queries a dependency key.

**Change.** Keep `exact_matches` as the exhaustive representation for identical exported trees: one group per full key, members listed, no pair objects. For definitional-equality candidates, retrieve by indexes instead of `combinations`:

- exact structural class: the `exact_matches` group (`detect.py` lines 695-713)
- signature: the existing `type_key` and `skeleton_key` columns and indexes (`index.py` lines 104-105)
- rare-subterm posting list: subterm key to declaration ids. A posting whose document frequency is above the recorded `max_df` emits no pairs
- typed law profile: slice 4's `law_candidate` row, joined on `(subject_operation, substitution_signature)` (`detect.py` lines 1396-1402)
- bounded generation: a caller budget. If the index would return more than the budget, return the budget, the omitted count, and `exhaustive=false`

This slice does not add a dependency-fingerprint table or key. `deps_type` stays the field it already is.

`bucket_pairs` may remain as a reference implementation for buckets whose size is at most the budget. Above that size the reference path must refuse rather than allocate. Bounded search and exhaustive search are different result flags. A truncated result must not be passed to `verify_pairs` under an exhaustive label.

**Construction and query cost.** Counted in declarations, subterms, or the caller budget. Omitted-pair arithmetic is a count, not a list of pair objects. These four costs are not a complexity theorem for Lean's kernel. The current `bucket_pairs` cost stays the one in the architectural review: mode `all` on one group of `n` builds `n(n-1)/2` pair objects before the cutoff, and each rare subterm builds at most `C(max_df, 2)` combinations before its own cutoff.

- Exact structural class. Construction is one pass over declarations that have a body, grouped by the full key (universe count, type tree, body tree), with each later member compared to the first (`detect.py` lines 695-713). Query returns that group's members and allocates no pair per unordered pair in the group.
- Signature. Construction is the declaration row ingest already writes, including the existing `decl_type_key` and `decl_skel` indexes (`index.py` lines 104-105). Query is `query_declarations` (`index.py` lines 519-534): one page, `LIMIT` in 1..10000, filtered by `type_key` or `skeleton_key`. Rows past the page are a remaining count.
- Rare-subterm posting list. Construction walks each subterm occurrence once. Pair objects are allocated only for a posting with `df` from 2 through `max_df`, at most `C(max_df, 2)` per such posting, and then only for the different-type remainder under the default of `subterm_candidate_pairs`. Query returns the declaration ids on that posting.
- Typed law profile. Construction is one `law_candidate` row per `LawHit` once slice 4 stores it, not a row per declaration pair. Query returns the hits that share the join key. It does not enumerate declaration pairs.

**Mathematical obligation.** None beyond the existing one: a candidate is not an equality. Structural agreement still requires `structural_agreement`, not the hash (`detect.py` lines 667-676).

**Tests.** Extend `test_hot_bucket_cutoff_recorded`. Add a synthetic bucket of 1,000 declarations with one shared type key and distinct bodies. The bounded API returns at most the budget and reports omitted pairs equal to the cross or all count minus the budget. It must not construct the omitted `CandidatePair` objects. A hash-collision fixture stays `test_hash_collision_never_merges`. Add a posting whose document frequency is above `max_df` and assert that it emits no pairs. Add a truncated result and assert that `verify_pairs` refuses it when the caller passes `exhaustive=true`. There is no dependency-fingerprint fixture.

**Performance.** On that 1,000-declaration fixture, peak pair objects at most the budget. Record the all-pairs count as a number, not as a list. S2's 10,000-file gate uses the same API on whatever subset slice 2 extracted. A wall-time number is an output of the run, not a target invented here. The upgrade trigger for a posting list that no longer fits memory is: the posting of one subterm exceeds the budget and the shard must be split. State that on the result. Do not add a service.

**Depends on.** Slice 2 for extracted rows. The synthetic fixture does not.

**Non-claims.** Not that every definitional equality is retrieved. The pilot table counts 7 different-body `rfl` successes (`omega_engine_one_aleph_ir/pilot/Aleph_IR_NF.md` line 24), and line 29 says body matching alone would miss seven of the twelve recompiled equalities. Not a complexity theorem for Lean's kernel. The four index costs above are the estimates this slice states. They are not that theorem. Not a dependency-fingerprint index.

## Slice 4 - Persist law profiles without promoting them

**Extends.** `LawHit`, `joined_profiles`, `add_law_candidate`.

**Observed limit.** Detection and the index are not connected. `PILOT_ROLE` covers five of the eight laws. Joins compare raw de Bruijn indices.

**Change.** Write each `LawHit` through `add_law_candidate` with `confidence` left `syntactic-lead`. The profile key remains `(subject_operation, substitution_signature)`. Store hypotheses, direction, universe count, and relation signature in `detail_json`, which the column already holds. Do not set `checked_edge`. Apply `shift_vars` (`omega_engine_one_aleph_ir/aleph_ir/detect.py` lines 1153-1172) only as a recorded alternative signature, kept beside the unshifted one. A join on the shifted signature is a second lead, not a correction of the first.

**Mathematical obligation.** A stored profile does not satisfy a normal-form contract and does not discharge hypotheses.

**Tests.** Existing law-shape tests in `test_detect.py` (`test_one_direction_classifier_is_near_miss` through `test_parameter_substitution_mismatch_refused`). Add one profile whose shifted and unshifted signatures differ, and assert both rows exist and neither is a `checked_edge`.

**Performance.** Ingest profiles for the S2 extracted subset with the existing transactional insert. No pair enumeration in this slice.

**Depends on.** Slice 2 for declaration rows. Slice 3 is not required to store a lead.

**Non-claims.** Not the status note's open item that the extra reconstruction and certificate leads satisfy complete contracts (`IMPLEMENTATION_STATUS.md` lines 138-140). Not recall on Discovery.

## Slice 5 - One bridge into existing `smplx.nf.contract.v0` contracts

**Extends.** No new contract id. Read `normal_forms/nf.derivation.pdnf.yaml`, `normal_forms/nf.derivation.irnf.yaml`, and `normal_forms/nf.change.bqnf.yaml` through `load_contract` / `validate_contract`. The meta-schema file `normal_forms/_golden_nfs/normal_form_contract_schema.yaml` is `smplx.nf.contract_schema.v1` (line 1). The three contracts' own `schema_version` is `smplx.nf.contract.v0`. Do not treat those two version strings as one version.

**Observed limit.** A law pattern is a syntactic lead. Contract fields `theory_status`, `contract_status`, and `verification_status` are separate fields in the meta-schema (`normal_forms/_golden_nfs/normal_form_contract_schema.yaml` lines 44-58). `qualifies_as_true_normal_form` is false on each of the three opened contracts. Rust already evaluates some fixtures; that evaluation is not a Lean proof.

**Change.** A bridge row is a candidate instance, stored beside the law profile, with these fields copied from the contract rather than re-declared: `protected_skeleton`, `erased_structure`, `excludes_anomaly`, `quadrilateral.lossless_join`, `dependency_preservation`, `syntactic_decision`, `terminal_routes`. The bridge row's states are exactly the contract's three status fields plus `edge_promoted` from verification, plus `certified_implies_authorized` (false on the opened contracts). A detected law sets none of them to a stronger value.

The three families, and only these declarations as candidates:

**Primitive Difference Normal Form** (`nf.derivation.pdnf`). Identity lines 3-12: `theory_status: established`, `contract_status: draft`, `verification_status: executable`. `protected_skeleton` is carrier, witness map, asserted relation, irreflexivity law (lines 25-29). `erased_structure` is witness multiplicity (lines 30-31). Proof obligations name upstream `19L57G1` sections, three as `upstream_theorem` and three as `open_upstream` (lines 84-108). `evaluate_sn_pdnf` (`code/rust/checks/normal_forms/cochain/sn_forms.rs` lines 86-141) checks a fixture's carrier size, an irreflexivity flag, and positive witness counts. It does not load a Lean declaration. The same name also exists on `code/rust/checks/normal_forms/cochain/evaluator.rs` (line 118) and `code/rust/checks/normal_forms/contracts/evaluator.rs` (line 1285). Those are separate functions. This slice cites the `sn_forms.rs` one.

Candidate Lean declarations, which are not that fixture:

- `OmegaCore.PrimitiveDifference` (`fm/lean/Aleph/LGGRPrimitiveDifference.lean` lines 13-18) is a structure with `δ`, `Zero`, and three `Zero` laws. `zeroRel_equivalence` (lines 39-43) packages those laws. It does not mention a witness count or multiplicity.
- The later namespace `PrimitiveDifference` in the same file (lines 1000-1032) defines `diff`, `isSame`, `diff_self`, `same_iff_eq`, `diff_antisymm`, and `diff_cocycle` on `Int`. Those are not `OmegaCore.PrimitiveDifference`.

Remaining obligation: a bridge instance has to say which of those two namespaces it is instantiating, and it still has to discharge the contract's open upstream obligations before `contract_status` can change. This slice does not discharge them. A fixture accepted by `evaluate_sn_pdnf` is not either Lean namespace.

**Integer Ray Normal Form** (`nf.derivation.irnf`). Lines 1-13: the file says no bound local contract evaluator is supplied; `theory_status: established`, `contract_status: draft`, `verification_status: absent`. Validation criteria require non-negative integer weights, gcd exactly 1, and a cross-multiplication identity (lines 64-70). `code/rust/checks/normal_forms/cochain/sn_dispatch.rs` has no `irnf` arm.

Closest opened Lean is `WeightProfile` in `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean`, which the header says restates `fm/lean/AnomalonCosmos/U1/19L57G1/WeightProfile.lean`. That restated path is not in this worktree, so it was not opened. `SameProfile` (lines 144-145) is cross-multiplication by totals on `Nat` weights. `profile_iff_ray` (lines 221-224) states that, on positive totals, `SameProfile` holds exactly when a common positive pair `a, b` scales the two assignments on the list. `profile_forgets_total` (lines 300-305) is one exhibited pair of assignments, not a statement about every assignment. This file does not state a gcd-1 primitive representative. It is not an IRNF instance.

Remaining obligation: either show a Lean declaration that states the contract's gcd criterion, or leave `verification_status: absent`. This slice does not add that declaration.

**Boundary-Quotient Normal Form** (`nf.change.bqnf`). Identity lines 5-11: `theory_status: proposed`, `contract_status: draft`, `verification_status: absent`. `qualifies_as_true_normal_form: false` is a different field, at line 60 under `definition.quadrilateral`. The formal statement names six Lean theorems, including `non_destructive_deletion_preserves_extremum` (lines 53-56). Those names were not found under `fm/lean/Aleph` or in `code/rust/checks/normal_forms`. `BqnfValidator::evaluate` (`code/rust/checks/normal_forms/cochain/bqnf_validator.rs` lines 377-418) returns `Unsupported` for `MAX`/`MIN` aggregates at lines 401-412. Proof obligations `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness` are `theorem_shaped` and point at a paper path (lines 141-149), not at a file opened in `fm/lean`.

Closest opened cochain declarations are the ones experiment B names. They are not the six missing theorem names, and they do not by themselves satisfy this contract.

**Tests.** Schema validation of the three YAML files through the existing checker, plus one adversarial fixture that feeds a `classification` law hit into the bridge and expects `edge_promoted=false` and unchanged contract statuses. Reuse patterns already in `code/rust/checks/normal_forms/tests/contracts_evaluator.rs` only for PDNF fixtures that already exist there. Do not add an IRNF evaluator in this slice.

**Performance.** Loading three contracts is constant in the corpus. No corpus gate.

**Depends on.** Slice 4 only for the law-profile side of the bridge row. The contract read itself does not.

**Non-claims.** Not normal-form qualification, not operational authorization, not a new catalogue, not that `verification_status: executable` on PDNF is a Lean check.

## Slice 6 - Substitutions into the existing `SameProfile` schema

**Extends.** `SameProfile` in `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` lines 144-145: `∀ p ∈ l, w p * total l v = v p * total l w`. The comment at lines 142-143 says this is stated without division. `skeleton` (`ir.py` lines 74-95) erases levels and literal values and keeps de Bruijn indices and binder kinds. That function is not a substitution into `SameProfile`.

**Observed limit.** Experiment C already names this schema. The tree contains no least-general generalization of two arbitrary exported type trees. Absence of that procedure is not a blow-up, a silent result, or a failed check on an opened path. A new generalization procedure is not justified: no opened caller needs one, `skeleton` is not that algorithm, and a hand-named generator taken from an existing theorem does not need one. Slice 7 keeps the certificate and the residuals.

**Change.** For the declarations experiment C lists, record each one as a substitution into the existing `SameProfile` definition, together with the hypotheses that substitution does not supply. `profile_refl` substitutes `v := w`. `profile_symm` reverses the two assignments. `profile_trans` keeps `0 < total l v` (`WeightProfile.lean` lines 154-156). This slice does not compute a pattern and two substitutions for an arbitrary pair of exported type trees. It does not emit `Eq`, `Iff`, or a contract instance. The certificate and the residuals stay on slice 7.

**Mathematical obligation.** A substitution list is not a proof that the declarations are instances of a theorem, and it is not proof minimality. Experiment C names the family and the hypotheses.

**Tests.** The recorded substitution for `profile_trans` must still contain `0 < total l v`. `omega_engine_one_aleph_ir/tests/fixtures/reversed_implication.lean` and `omega_engine_one_aleph_ir/tests/fixtures/universe_difference.lean` are outside this schema. A run that records either fixture as a substitution into `SameProfile` fails.

**Performance.** The list is the rows in experiment C. It does not allocate pairs and it does not call `bucket_pairs`. Exporting the family is an S2-sized job.

**Depends on.** Slice 2 for the exported trees of this family. Slice 3 is not required. Slice 5 is not required.

**Non-claims.** Not a general anti-unifier. Not proof minimality. Not a claim that the substitution list covers every theorem with a similar name.

## Slice 7 - One reconstruction certificate on a bounded collection

**Extends.** `Interner.reconstruct` (`ir.py` lines 157-168) and the obstruction witness (`obstruction.py` lines 214-219). The proposed C0-C4 vocabulary stays a label on the certificate, not a new type in the kernel.

**Observed limit.** Subtree sharing has no cost that includes adapters and residuals. The assignment's `CR` ratio is not implemented.

**Change.** For one collection, experiment A, experiment B, or experiment C, write a certificate whose fields are: the generator, the parameter list, the reconstruction steps, the residuals, and the scope. Cost is a triple of counts the certificate computes from exported trees: nodes in the collection, nodes in the generator plus parameters, nodes in the residuals. Adapters and the certificate's own tree count in the denominator. If reconstruction disagrees with `Interner.reconstruct` or with the Lean statement named in the certificate, store the counterexample and do not publish a ratio.

When the collection is experiment A, the certificate names `Descends`, `Adequate`, `quotientStep`, `adequate_iff_quotient`, `profile_recoverable_from_adequate`, and `profile_recovers_base` as separate statements, with the domains in the experiments note. `Descends` (`fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` lines 27-28) is the proposition `Aleph.Obstruction.Factors p (p ∘ t)`. The comment at line 16 says that means a total decoder `∃ tbar : R → R` exists; the `abbrev` is not that function. `quotientStep` (lines 98-100) is the endomorphism `Image p → Image p`. `adequate_iff_quotient` (lines 111-112) says `Adequate p t` holds exactly when such an endomorphism exists. `profile_recoverable_from_adequate` is `Recoverable` on `Image q`. `profile_recovers_base` is `Factors` from the behavioral-profile codomain back to `p` at the identity. A certificate that replaces `Descends` with the quotient statement fails. When the collection is experiment C, the generator is `SameProfile` plus the substitution list from slice 6, and the residuals stay on this certificate. Experiment A and experiment B do not use that substitution list.

**Mathematical obligation.** The certificate names the scope of each equivalence it uses. It does not erase a residual it lists. It does not apply a C2 `rfl` outside the environment recorded on that edge.

**Tests.** A certificate that drops `empty_source_no_factors` while claiming to represent `Factors` must fail and keep that theorem name as the separating witness. A certificate that identifies `FiniteCochain.Cochain1` with `Aleph.CyclePeriod.C1` must fail; `finSum_eq_period` states agreement for `CyclePeriod.C1` only (AnchoredCycle.lean lines 92-97). On an experiment A certificate, replacing `Descends` with `adequate_iff_quotient` must fail and keep both names.

**Performance.** The collection is the declarations named in the chosen experiment, not S4. Node-count cost is linear in the exported trees of that collection.

**Depends on.** Slice 2 for the trees. Slice 6 when the collection is experiment C, because the generator is `SameProfile` plus the substitution list. Experiment A or experiment B does not use that list. A hand-named generator taken from an existing theorem in A or B does not depend on slice 6.

**Non-claims.** Not a corpus compression ratio. Not byte-minimality of proofs. Not deletion of the source declarations.

## Slice 8 - Benchmarks, then a parity gate for any Rust detector

**Extends.** `omega_engine_one_aleph_ir/tests/run_regression.py` and the Python detector. Rust detector code is out of scope until the gate passes. `src/aleph/ir` is not that detector.

**Observed limit.** Design note line 87 says no full-corpus performance or recall claim is made there. Status lines 132-135 propose a bounded inventory dry run and say a missing artifact stays unverified. They do not report a corpus timing. The only Rust Aleph IR crate is the component-boundary check.

**Change.** A benchmark script, still Python, records for a synthetic bucket and for the latest accepted stage: eligible records, largest bucket, pair objects constructed, omitted count, exhaustive flag, wall time, and SQLite size. Compare the bounded API to `bucket_pairs` only when the bucket is small enough that `bucket_pairs` is allowed to run (slice 3's refusal cap). A Rust port, if written later, must match Python on `test_detect.py` classifications, on the incomplete counts, and on the five-path component witness before it may be called production. Until then Python is the reference.

**Mathematical obligation.** None. A faster index is not a stronger theorem.

**Tests.** The existing strict regression remains the pilot gate. Add the 1,000-declaration synthetic bucket from slice 3 as a timing fixture that asserts counts, not a wall-time ceiling copied from another machine.

**Performance.** Report S0 through the latest stage actually run. Do not mark S4 passed because S2 passed. SQLite size and wall time in this report are measurements. They are not the caller-supplied disk and CPU budgets that stop an S0-S4 shard. Those budgets are stated with the staged gates, and this slice does not invent a numeric default for them.

**Depends on.** Slices 1-3 for the numbers it reports. Slices 4-7 are not required to benchmark inventory and candidates.

**Non-claims.** Not a Mathlib comparison. Not a production migration.

## Slice Astra should authorize first

Authorize slice 1 first.

`package` does not separate two files that share `module_canon`. Those imports are `ambiguous`, and `_closure_digest` returns a fingerprint without the `incomplete` status that `_closure_report` stores. The Math `.lean` listing in the review is a file count taken at `21b6efdd66`, not a closure digest, so it does not show that a current digest is truncated. Extraction, candidate indexes, and replay still store results under that module identity. The compression receipt is in the tree and says the 315-pair verify exited 1 with no classified receipt. Recovering that batch is slice 2. Indexing pairs before both paths of an ambiguous module are stored would keep candidates under an unresolved name.

Slice 1 is reviewable without Lake, without a new database, and without a detector change. Its tests are extensions of `test_ir003_inventory.py`. The S0 gate is about 100 files.
