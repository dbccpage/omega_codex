# Claim ledger — MUSE-IR-001 + MUSE-IR-002 remediation

AuthorityEffect: None. Evidence classes: kernel-checked (Lean replay),
executable construction, finite exhaustive, arithmetic/syntactic lead,
supplied (not recomputed). Toolchain: Lean 4.35.0, toolchain-upgraded
vs Astra's 4.33.0 pilot unless stated.

Final review adds exported structural comparison independent of caller
hints, schema-v4 audit-qualified edge identity, and superseded-evidence
query/deduplication checks. The 196-test suite has 193 passes and three
explicit missing-pilot skips. See REMEDIATION_LOG.md for reproduced
failures, repairs, and the inherited hosted-CI failures.

| # | Claim | Class | Evidence | Does not establish |
|---|---|---|---|---|
| IR-01 | 39-file pilot pairs/laws/adjudication reproduce byte-identically under 4.35.0 (29 pairs 5/7/1/1/15; 42 hits 18/15/7/1/1; 12 rfl axiom-free). Review: reported, independent replay outstanding. MUSE-IR-002: raw-byte sha256 comparison + pinned manifest; strict regression fails on missing evidence (27/27 strict pass locally) | kernel-checked + executable | baseline outputs; tests/reproduction_manifest.json; run_regression.py --strict | 4.33.0 behaviour; corpus prevalence/recall; independent replay by reviewer |
| IR-02 | Record count 2,414 vs Astra 2,415: +4 thm = FiniteDistinction source drift (identified by name); −5 def = toolchain helper-emission effect (not decl-identified) | executable | pinned-bytes compile/export diff; 38/39 blobs match pin | Identity of the 5 defs |
| IR-03 | Detector recovers all 42 pilot law hits and exactly 29 cross pairs on pilot IR; +63 reconstruction and +19 certificate leads are extensions beyond pilot shapes | executable (syntactic leads) | detect run on decl.jsonl, 0 pilot hits missing | That extra leads satisfy complete law contracts |
| IR-04 | Failed `rfl` ⇒ unresolved, never inequivalence; `sorryAx` demotes; axioms recorded per edge. MUSE-IR-002: relation-specific class requires validated edge contract (structural shape checker); proved-but-mismatched statement = `kernel-checked-statement`, not promoted (And.intro counterexample test). Env digest is a labelled partial replay fingerprint, provenance-binding use prohibited | executable tests + kernel-checked fixtures | verify tests; test_remediation_slice_b.py (14) | Contracts beyond implemented shapes (conservative demotion); complete environment binding |
| IR-05 | Incompatible law joins refused for implemented compatibility predicates only | executable tests | detect tests, classifier-N + decoder-M case | Compatibility notions not implemented; validity of compatible joins |
| IR-06 | When `max_pairs_per_bucket` is below the eligible count, indexed scoring stops at that budget (`scores_evaluated` ≤ budget) and `incomplete=true`. The uncapped bucket remains exhaustive and still scores every eligible pair. Omitted pairs do not establish inequivalence. `verified_pairs` is 0 at detection. The exhaustive reference remains quadratic | executable tests | detect tests; tests/test_aleph_ir_005.py | Completeness of a truncated bucket; inequivalence among omitted pairs; bounded runtime of the uncapped reference |
| IR-07 | LLR append obstruction finite model: [7],[8] merged at [0], append 7 separates; 0 of 729 word functions is an append decoder | finite exhaustive | obstruction tests | General append theorem (owned by PartitionAppendObstruction.lean, supplied) |
| IR-08 | Partition refinement returns coarsest stable refinement, ≤ \|X\|−b₀ strict passes, distinguishing word per split | executable vs brute force | 150 seeded random instances | Infinite carriers; partial transitions without policy |
| IR-09 | Joint-intersection fiber test catches three-way lawful-response failure pair tests miss | executable construction | obstruction tests | General lawful-response theory |
| IR-10 | Inventory resume key = source digest + revision + package + pinned/checked toolchain + imports + closure digest. The acyclic closure digest is `dep-fp/v1` (version, source digest, and sorted child fingerprints). That formula is not the digest of a cycle. Incomplete closures, including cycles, store an empty certificate. Two-pass discovery/resolution; toolchain/dependency changes invalidate transitively; quoted identifiers parsed. (Pre-remediation claim incorrect across environment changes — review P1, fixed) | executable tests | TestInventoryResumeKey; tests/test_aleph_ir_005.py TestFingerprints | Corpus-scale performance (~185k files untested) |
| IR-11 | Index schema v2: recursive content-keyed immutable expr DAG (Resolve(Persist(e))=e tested, 300 generated trees, both insertion orders); environment-qualified identities per relation; invalidation propagates to derived evidence; active replacement after stale. (Pre-remediation persistent DAG + evidence identity incorrect — review P0/P1, fixed; v1 DBs refused, re-ingest) | executable tests | test_remediation_slice_a.py (15); pilot ingest 2,569 records | Concurrent-writer behaviour; checked_edge identity excludes axiom audit (same theorem/env dedups to first) |
| IR-12 | ExportIR superset extraction: 2,569 records incl. ctor/recursor/inductive from pilot oleans, 2.6 s. MUSE-IR-002: shared versioned schemas; end-to-end source→compile→ExportIR→index→detect→verify→checked_edge→evaluate test passes without manual conversion | executable | integration run; test_schemas_e2e.py (12) | `quot` kind (compiles, unexercised); proof bodies (flag off); third-corpus derivation untested |
| IR-13 | Evaluation on pilot ground truth: normalized-tree 5/13 bridges, name-search 2 false promotions, replay 0 false promotions, stale-toolchain evidence never promoted. MUSE-IR-002: evaluator consumes exporter/verifier schemas directly (source_file/level_params, class/relation) | executable on pilot ground truth | evaluate + regression; e2e test | Held-out recall; other corpora; conditional/propositional scored UNRESOLVED (recorded decision) |
| IR-14 | Adversarial fixtures (9 shapes) compile and behave as asserted; MUSE-IR-002: tests exercise shipped ExportIR.lean by default, not external pilot exporter | kernel-checked fixtures + executable | 9 fixtures under 4.35.0, 15 tests | Detector/exporter behaviour on untested adversarial shapes |
| IR-15 | LLR harness consolidated under `llr/`, Lean owners and historical evidence unchanged | finite Python checks | baseline report §5, test_llr_combined.py, test_llr_integration.py | Typed occurrence selection body (file not in 39, headline only) |
| IR-16 | Astra pilot numbers at 4.33.0 (2,415 records etc.) | supplied | Aleph_IR_NF.md, pilot TSVs | — (not recomputed at 4.33.0; out of scope per toolchain decision) |
| IR-17 | `AlephIR.BallNormalForm` on the demo `f a a` / `f b b` reuses one hole and reconstructs both inputs in Python. The consolidation ratio stays unmeasured: proof bodies were not replayed. A tampered substitution fails `ball verify`. Fixture checks for experiments C, A, and B do not count as Lean replay | executable construction | `python -m aleph_ir.ball`; tests/test_aleph_ir_005.py TestBall | Lean `rfl` replay; proof compression; corpus extraction; Fugu participation |

Open: corpus inventory dry run, quadratic scoring on the uncapped exhaustive bucket,
law-lead precision sample, hold-out evaluation, typed occurrence owner,
independent pilot replay, complete environment binding, checked_edge
axiom-audit identity. CI failures on PR #1273 appear unrelated
(missing TypeScript/Rust paths; PR touches only omega_engine_one_aleph_ir/) but base
equivalence is unestablished — not claimed. See
IMPLEMENTATION_STATUS.md and REMEDIATION_LOG.md.

## MUSE-IR-003 (second review, head 4b578929)

| # | Claim | Class | Evidence | Does not establish |
|---|---|---|---|---|
| IR-17 | Contract validation on elaborated proposition (ExportIR --env-query); surface parser prefilter only; vacuous ∀h:False iff/separation and specialized P 0↔Q 0 reproduced as false promotions pre-fix, now vacuous-no-promotion / specialized-agreement, not promoted; scope classes declaration-wide/full-domain/specialized/conditional/separating-witness/vacuous/kernel-checked; export failure ⇒ no promotion incl. rfl | kernel-checked fixtures + executable | tests/test_ir003_contract.py (22) | Vacuity beyond exact False/Empty binders; defeq-but-not-tree-equal binder types (demote); permuted/diagonal telescopes (specialized) |
| IR-18 | Inventory: complete-snapshot deletion reconciliation without `expected`; invalidation unbounded + immediate (all resume-key mismatches stale at batch=1, reprocessing bounded); incomplete discovery deletes nothing, including a walk that yields one file and then raises | executable tests | tests/test_ir003_inventory.py (15) | Atomic snapshot under concurrent mutation; one DB per root |
| IR-19 | Index schema v3: content-addressed checked-edge identity incl. proposition/contract/scope/hypotheses/substitution/proof artifact/env manifest (theorem name attribute only; two check0 propositions distinct; proposition-less = incomplete, unpromotable); FK + transactional Active(e)⇒Active(src)∧Active(dst), stale/nonexistent insertion rejected; DAG resolve verifies child keys/lengths/cycles; module_build immutable attempts | executable tests | tests/test_ir003_index.py (23) | v2 DB migration (refused, re-ingest); environment-compatible requires full-manifest kind (partial fingerprint never reaches it) |
| IR-20 | Evidence levels historical/toolchain-compatible/environment-compatible/current-replay; recorded-evidence (was lean-replay, alias retained); same version + changed environment or equal partial fingerprint ⇒ no current promotion when expected_environment supplied | executable tests | test_ir003_index.py; strict regression 27/27 | Fresh replay (current-replay requires caller-asserted replay) |
| IR-21 | PR #1274 six-pair corpus: Joint/joint(recon) + FiberConstant/Refines(recon) declaration-wide definitional; fin_pigeonhole + joint_eq_iff Eq full-domain; Factors/Recoverable conditional only (unconditional attempt failed, not merged); RealizedReportFiber/Image Eq proved-propositional | kernel-checked (extracted Discovery decls; staged FiberDescent failed compile at line 243 during concurrent remediation — fence) | tests/pr1274_corpus_eval.py; PR1274_EVALUATION.md | Detector recall on full Discovery corpus; staged-module import path |

Review repair: a matching certificate hash alone is not replay evidence, so
mathematical consolidation stays unmeasured. Ball checks the fixed workload
and derived stages rather than trusting self-reported originals.
