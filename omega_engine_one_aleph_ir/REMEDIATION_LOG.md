# Remediation log (MUSE-IR-002)

## Final merge review — 2026-12-13

Reviewed head `2f5220df310835fcf32fe1af277930c5f32e7f4c` against
base `cf80c893245e0de65906f4d519d406d766444569`. All 40 changed
paths are additions under `omega_engine_one_aleph_ir/`. No merge conflicts existed.

Three findings were reproduced by four failing regression tests.

- `verify.py` classified a wrapper as exact-structural when the caller
  supplied `same_body=True`. It also missed actual structural equality
  when the hint was false. Classification now compares the freshly
  exported type/body trees and universe counts. The original hint is
  retained as `claimed_same_body`. Missing bodies cannot establish
  structural identity. Equality still requires successful Lean replay.
- `index.py` omitted axiom audits from edge identity and silently kept
  the first audit. Different audits now produce different immutable
  rows. The changed identity has schema version 4. Databases with
  earlier versions are refused for recreation and re-ingestion.
- Superseded evidence could appear in default current queries, carry
  `currency=current`, or be returned by deduplication. Default queries
  now exclude superseded declarations/edges/counterexamples. Historical
  evidence is labelled accordingly. Reinsertion cannot return historical
  edges, counterexamples or law candidates as current evidence.

Validation uses Python 3.12 and Lean 4.35.0. The full suite discovers
196 tests, with 193 passing and three explicitly skipped because frozen
pilot evidence is absent. All Lean verifier tests execute. The skipped
tests concern supplied pilot pairs, supplied pilot laws, and strict
comparison with supplied artifacts. No fresh strict-pilot reproduction
is claimed. New tests also cover superseded law candidates and refusal
of schema-v3 databases.

Hosted CI at the reviewed head failed before the new package tests ran.
The fast job `150979864138` failed fetching the missing
`omega_engine/crates_rs/Cargo.toml`. The base tree also lacks that path.
Web job `150979864219` failed on imports from
`omega_engine_woland/infrastructure/providers` and migrated Rust fixture
paths. Base revision `cf80c893` already contains the same web import
files and lacks `anomalon/omega_engine_woland`. The PR changes none of
these inputs or the workflow. These specific failures are inherited
path-migration failures. No full base CI rerun or green hosted-CI result
is claimed. Shared CI migration remains outside this detector repair.

Review and repair were performed by one investigator. AuthorityEffect
remains None. Passing fixtures establish the implemented contracts and
their finite examples, without a corpus-scale recall or speed claim.

AuthorityEffect: None. Entries appended per slice; each records finding
verification, fix, contract changes, and test evidence.

## Slice C — P1 inventory resume/invalidation (2026-12-13)

Finding verified against code before fixing (repro script, pre-fix):
- Resume/skip decision was source sha256 + previous classification only
  (`inventory.py` scan loop): rescan with pinned 4.33.0 / checked 4.35.0
  after an ok scan skipped both files; stale `ok` survived the mismatch.
- Closure digest resolved against the state DB populated so far in walk
  order: importer `A.lean` (walked before `Sub/B.lean`) got an incomplete
  closure (`Sub.B=?`), and a later dependency change left the importer's
  closure digest unchanged (importer skipped indefinitely).
- Import parser regex `[A-Za-z0-9_.]+` truncated `import Aleph.«foo-bar»`
  to `Aleph.` and dropped `import «my-mod».Foo` entirely.

Fix (`aleph_ir/inventory.py`):
- Two-pass scan. Pass 1 (discovery) walks the whole tree and records
  path/digest/module/imports in a SQLite temp table, making no
  classification decisions. Pass 2 resolves each file's transitive import
  closure against the complete discovery set, then classifies. Closure
  digests are therefore complete and independent of walk/scan order and
  of batch limits; batch still bounds records (re)classified per pass and
  an interrupted/batched scan resumes by re-running discovery and
  skipping records whose resume key still matches.
- Resume key: a record is skipped only if source sha256, repository
  revision, package, pinned toolchain, checked toolchain, parsed imports,
  and import closure digest all match the current scan and classification
  is terminal (ok|unsupported). Any difference invalidates: record
  rewritten, classification recomputed, compile/extraction statuses
  reset. Dependency source changes change importers' closure digests, so
  importers invalidate transitively; an external import that later
  appears in the tree likewise changes the digest (`name=?` → `name=sha`).
- Quoted module identifiers parsed generally: any component may be
  `«...»` (`Aleph.«foo-bar»`, `«my-mod».Foo`, `Aleph.«a.b».C`), preserved
  as written in `imports`; closure matching/digests use a canonical form
  with components unquoted, so `Aleph.«foo-bar»` resolves to
  `Aleph/foo-bar.lean` and the digest is quoting-style independent.
  Optional `public`/`private` import prefix also accepted.
- `stats["remaining_estimate"]` now reports records left pending by the
  batch limit (was always `None`).

Contract change (existing test updated):
- `tests/test_inventory_ir_index.py::test_invalidation_on_change`:
  `invalidated` 1 → 2. Changing `A.lean` now also invalidates `C.lean`,
  which imports `A`, via its closure digest. This is the intended new
  contract, not a regression.

Acceptance tests added (`TestInventoryResumeKey`, 4 tests):
1. Toolchain-change rescan invalidates previously ok (mismatch →
   unsupported, compile status reset; matching upgrade also reprocesses;
   revision and package changes likewise; unchanged rescan still skips).
2. Dependency source change invalidates transitive importers' closure
   digests and resets their statuses.
3. Closure digest complete and order/batch independent: importer's
   digest equals the hand-computed digest over the dependency's source
   digest in both a full scan and a batch=1 interrupted/resumed scan.
4. Quoted-identifier imports parse to the correct module names and
   resolve for closure/invalidation purposes.

Test evidence:
- `python3 -m unittest tests.test_inventory_ir_index`: 17 tests, OK,
  exit 0 (13 pre-existing incl. 1 updated expectation, 4 new acceptance).
- `python3 -m unittest discover -s tests`: 92 tests, OK, exit 0.
- `python3 tests/run_regression.py`: pass=19 fail=0 skip=0, exit 0.
- Pre-fix repro re-run post-fix: quoted imports parse correctly,
  toolchain-mismatch rescan reprocesses (ok → unsupported), dependency
  change changes the importer's closure digest.

## Slice A — P0 DAG identity + P1 index identity (2026-12-13)

Findings verified against code before fixing (repro, pre-fix):
- P0 confirmed. `Interner.node_key()` hashed `(tag, scalars, child_local_ids,
  child_pos)`; `index._intern_into` used a fresh `Interner` per expression
  and `UPDATE expr_node SET child_ids_json` overwrote existing rows.
  `t1=["@",["c",[None,"f"],[]],["nat",1]]` and
  `t2=["@",["c",[None,"g"],[]],["nat",2]]` both had root key
  `0df95f51…`, aliased to one `expr_node` row, and persisting t2 rewrote
  that row's children to t2's — t1 no longer reconstructed.
- P1 confirmed. `module_build` UNIQUE omitted package/import-closure
  digest (same module/source/toolchain, different package+closure →
  same row id, first values kept); `declaration` UNIQUE omitted
  `module_build_id`; `law_candidate` UNIQUE omitted detail;
  `checked_edge` UNIQUE omitted theorem_name/environment;
  `counterexample` UNIQUE omitted witness/scope; `invalidate_module`
  touched declarations/module_build only, no derived-evidence stale
  propagation; re-ingesting an identical declaration at the default
  evidence_version after invalidation deduped against the stale row,
  leaving no active row.
- Adjacent defect found while fixing: `Interner.intern` on a non-list/
  empty tree stored a 3-tuple node; `reconstruct` unpacks 4-tuples.
  Fixed to the 4-tuple invalid node.

Fix:
- `aleph_ir/ir.py`: `node_content_key(tag, scalars, child_pos, child_keys)`
  = sha256 over `["expr-node-v2", tag, scalars, child_pos, child_keys]`;
  `Interner` memoizes content keys bottom-up, `node_key()` returns the
  content key (stable across interners/processes, independent of local
  ids and interning history). `CHILD_POS` factored out.
- `aleph_ir/index.py`: schema version bumped 1 → 2 (`SCHEMA_VERSION`,
  `PRAGMA user_version`). No production DB, so no in-place migration:
  `init_db` refuses a pre-v2 DB with an explicit error (recreate +
  re-ingest) instead of silently keeping v1 identity semantics.
  - `expr_node` gains `child_keys_json`, `child_pos_json`. Persist is
    INSERT OR IGNORE with final child row ids, then full structural
    comparison (tag, scalars, child positions, child content keys,
    child row ids) on key match; mismatch raises `NodeKeyCollision`,
    never UPDATEs. New public `persist_expr` / `resolve_expr`;
    `resolve_expr` re-derives each node's key from stored structure.
    Invariant: `resolve_expr(conn, persist_expr(conn, e)) == e`.
  - `module_build` UNIQUE += `package`, `import_closure_digest`
    (identity fields NOT NULL, `None` normalized to `""`).
  - `declaration` identity qualified by build via partial unique index
    over active rows: `(module, name, owner, exact_key,
    COALESCE(module_build_id,0), evidence_version) WHERE stale=0 AND
    superseded_by IS NULL`. COALESCE keeps the no-build case inside the
    identity; partial-over-active lets re-ingest after stale insert an
    active replacement at the same evidence_version while the stale row
    is retained. `query_declarations` now also returns `module_build_id`.
  - `law_candidate` UNIQUE += canonical `detail_json` (per-instance;
    dict key order does not create distinct rows).
  - `checked_edge` UNIQUE += `theorem_name`, `environment`.
  - `counterexample` UNIQUE += canonical `witness_json`, `scope`.
  - `stale` column on all three derived tables.
    `invalidate_module` stales declarations by module or by the
    module's builds and propagates stale to law candidates (decl),
    checked edges (src or dst), counterexamples (src or dst).
    New `invalidate_build(conn, build_id)` does the same per build.
  - `add_law_candidate` / `add_checked_edge` / `add_counterexample`
    now return the row id (additive; previously `None`).

Contract changes: no existing test updated. Additive only:
`query_declarations` rows gain `module_build_id`; `add_*` return ids;
index CLI `init` output gains `schema_version`. Residual, out of slice
scope: `checked_edge` identity does not include `axiom_audit_json`
(same theorem/environment, different audit dedups to first audit);
re-upserting an identical superseded `module_build` returns the
superseded row (build identity is not partial-over-active).

Acceptance tests added (`tests/test_remediation_slice_a.py`, 15 tests):
- P0: t1/t2 root keys differ; key stable under polluted interner;
  both insertion orders plus interleaved third tree sharing subterms,
  DB reopened, all reconstruct; ingested declarations do not alias;
  persist immutability (existing rows byte-identical after later
  persists); planted key collision raises `NodeKeyCollision` on persist
  and resolve, stored row untouched; Resolve(Persist(e))=e over 300
  generated trees (all tags incl. let/proj/levels), re-persist hits
  same roots, verified after reopen.
- P1, one per relation: schema v2 + v1 refusal; module_build closure/
  package distinctness + dedup + None normalization; declaration
  build qualification incl. NULL-build dedup; law per-instance;
  checked_edge theorem/environment; counterexample witness/scope;
  stale propagation via module (unrelated evidence stays active) and
  via build; re-ingest identical after stale at default
  evidence_version leaves active replacement, stale retained, then
  dedups normally.

Test evidence:
- Baseline before changes: `python3 -m unittest discover -s tests`:
  88 tests, OK, exit 0.
- `python3 -m unittest tests.test_remediation_slice_a
  tests.test_inventory_ir_index`: 32 tests, OK, exit 0.
- Full suite after: `python3 -m unittest discover -s tests` from
  `omega_engine_one_aleph_ir`: 107 tests, OK, exit 0 (includes concurrent slices'
  tests present in staging at run time).

## Slice D — P1 schema unification + end-to-end + P1 regression harness

AuthorityEffect: None. Findings verified against code before fixing
(reproduced: ExportIR row through `evaluate.load_ir` gave `file=''`,
`universes=0`, `corpus='Math'`; verifier JSON array through
`load_edges` raised `AttributeError`, JSONL form gave
`evidence='UNRESOLVED'` with the full toolchain string unmatched).
No finding refuted.

Fixes:
- New `aleph_ir/schemas.py`: shared versioned declaration record
  (`DECLARATION_SCHEMA_VERSION=1`, matching ExportIR's emitted
  `schema_version`) and evidence record (`EVIDENCE_SCHEMA_VERSION=1`).
  `normalize_declaration_row` accepts ExportIR dicts
  (`source_file`/`level_params`/`type_tree`/`body_tree`),
  `ir.DeclRecord` dicts, evaluator dicts (`file`/`universes`/`type`/
  `body`), and pilot 6-field list rows; universe count is
  `len(level_params)`, source identity and corpus are derived in one
  place (`corpus_of`: explicit > Aleph/Math component in path/module/
  namespace > pilot `out/` layout > module head/source stem; generic
  corpora are no longer silently `Math`). `normalize_evidence_row`
  accepts verifier rows (`class`/`relation`, full toolchain string +
  label), pilot TSV rows (`Aleph`/`Math`/`evidence`|`check`), and
  generic rows; fine class maps to coarse evidence
  (exact-structural/kernel-definitional→RFL, proved-logical-iff→IFF,
  verified-separating-counterexample→SEPARATED,
  conditional/proved-propositional/unresolved→UNRESOLVED — conditional
  and propositional proofs are not equivalence bridges), toolchain
  normalizes to the bare version with the raw string preserved, and
  producer extras pass through. `parse_rows_text` format-sniffs JSON
  array / JSONL / TSV. Both old and new field names are consumed, so a
  producer mid-change cannot silently break a consumer.
- `evaluate.py`: `load_ir`/`load_edges` canonicalize through `schemas`
  (new `decl_from_row`/`edge_from_row`); `Decl` gains
  `module`/`level_params`/`schema_version`, `Edge` gains
  `fine_class`/`owner` (additive defaults); lean-replay compares
  toolchains by normalized version; report gains `corpora` counts.
  Contract change recorded: non-Aleph, non-pilot-layout declarations
  now classify by module/source instead of defaulting to `Math`
  (pilot `out/` layout unchanged; regression numbers unchanged).
- `verify.py` (additive): rows now also carry `schema_version`,
  coarse `evidence`, and `toolchain_version`; `class`/`relation` and
  the full `toolchain` string are preserved verbatim. ExportIR needed
  no change (already emits `schema_version: 1` declaration records).
- `tests/run_regression.py`: `--strict` flag and
  `ALEPH_REGRESSION_STRICT=1` turn missing-evidence SKIPs into FAILs
  (absent evidence exits 1; non-strict unchanged). Reproduced TSVs are
  compared as raw bytes with sha256 in the detail line, not parsed
  rows. New pinned `tests/reproduction_manifest.json`: raw-byte sha256
  + size for pilot `results.tsv`/`adjudicated.tsv`/`laws.tsv`
  (dcab83d1…/29e94933…/3e13cd96…, verified locally in
  `~/workspace/user/files`) and baseline reproductions incl.
  `decl.jsonl` (b8220705…, 4,899,520 bytes; pilot `decl.jsonl` is not
  present in `~/workspace/user/files`, so that digest pins the local
  baseline reproduction, not supplied pilot bytes — recorded in the
  manifest). Present artifacts are digest-checked in both modes;
  missing artifacts SKIP non-strict / FAIL strict.
- `tests/test_evaluate_adversarial.py`: exporter under test is now the
  shipped `lean/ExportIR.lean` by default (`$ALEPH_EXPORT_LEAN` still
  overrides explicitly); output canonicalized through `schemas`;
  `test_export_ran` asserts shipped path, `schema_version`, `.olean`
  source identity, and universe count = `len(level_params)`. No
  existing assertion weakened; the `row()` view is unchanged.

Acceptance tests added (`tests/test_schemas_e2e.py`, 12 tests):
- Schema units: ExportIR identity/universes/corpus, pilot+dict rows,
  generic corpus, verifier-array class/toolchain mapping (all seven
  classes), new canonical fields, toolchain normalization, format
  sniffing.
- End-to-end on a two-module fixture corpus (AlephSide/MathSide):
  Lean source → `lean -o` (4.35.0) → shipped ExportIR → index ingest
  (9 decls, `Aleph.IdU` universe_count=1 in DB) → `bucket_pairs`
  cross-corpus detection (wrapper pair found, `same_body=False`;
  same-body, IdU/IdV, Rank, EvenNat pairs found) → `verify_pairs`
  (wrapper `kernel-definitional`, same-body/Id `exact-structural`,
  EvenNat `proved-logical-iff` via supplied iff proof, Rank
  `verified-separating-counterexample` after failed rfl) →
  `checked_edge` rows persisted with those relations → `evaluate`
  consuming the verifier's JSON-array file and a ground-truth TSV
  as-is, no manual schema conversion in the test: corpora
  {Aleph: 5, Math: 4}, coverage 1.0, lean-replay hits 4/4 positives,
  promoted 4, false promotions 0, no toolchain flags;
  normalized-tree hits 2 (wrapper missed, as expected).
- Regression harness: strict absent-evidence exits nonzero (flag and
  env), non-strict absent exits 0; strict with pilot evidence present
  passes raw-byte comparison; fixture with identical parsed rows but
  different bytes FAILs byte-identical; manifest digest mismatch FAILs.

Test evidence (2026-12-13, Lean 4.35.0):
- `python3 -m unittest tests.test_schemas_e2e`: 12 tests, OK, exit 0.
- `python3 -m unittest tests.test_evaluate_adversarial`: 15 tests, OK,
  exit 0 (shipped ExportIR.lean).
- `python3 tests/run_regression.py`: pass=27 fail=0 skip=0, exit 0;
  `--strict` with evidence present: pass=27, exit 0; absent evidence:
  non-strict exit 0 (skip=10), `--strict` exit 1 (fail=10),
  `ALEPH_REGRESSION_STRICT=1` exit 1.
- Full suite `python3 -m unittest discover -s tests`: 119 tests, OK,
  exit 0 (includes concurrent slices A/B/C work present in staging).

Fences: pilot `decl.jsonl` bytes not available locally (manifest pins
baseline reproduction digest only); corpus derivation for corpora
other than Aleph/Math/pilot-layout is module-head based and untested
against a real third corpus; `conditional`/`proved-propositional`
mapping to UNRESOLVED is a scoring decision recorded above, fine class
preserved on the edge for any consumer that disagrees.

Slice D addendum (concurrent slice B contract change, same day): the
verifier gained class `kernel-checked-statement` (statement replayed
but shape did not validate against the claimed edge contract;
`edge_promoted=False`) and separating checks now require the
`L args ∧ ¬ R args` instance shape. `schemas.CLASS_TO_EVIDENCE` maps
`kernel-checked-statement` → UNRESOLVED explicitly, and the e2e fixture
uses predicate `Rank` with a separating instance
(`Aleph.Rank 7 ∧ ¬ Math.Rank 7`) instead of `Aleph.Rank ≠ Math.Rank`.
Re-run after adaptation: `tests.test_schemas_e2e` +
`tests.test_evaluate_adversarial` 27 tests OK exit 0.

## Slice B — P1 verification classification + P1 env digest (2026-12-13)

Findings verified against code before fixing (both confirmed, neither
refuted):
- Classification: `_validate_pair` required only that the statement
  mention both declaration names (regex containment), and the class was
  taken from the caller-supplied `kind` (`_KIND_TO_CLASS`).  The
  counterexample `A.f = A.f ∧ B.g = B.g` proved by `And.intro rfl rfl`
  and labelled `separating` would have been recorded
  `verified-separating-counterexample`.
- Env digest: `compute_env_digest` bound only the toolchain string,
  compiler path (not contents), direct imports' locatable `.olean`
  hashes (with a quoted-component path bug: `Aleph.«0.2.…»` resolved
  under `Aleph/0/2/…`), the `LEAN_PATH` list, and the preamble hash.  No
  transitive artifacts, no executable contents, no cwd, no compiler
  library directory.  Probe (Lean 4.35.0): the subprocess cwd is *not* a
  Lean search root unless listed in `LEAN_PATH`; relative `LEAN_PATH`
  entries resolve against it.  `lean --deps` reports direct deps only.

Fix, classification (`aleph_ir/verify.py`):
- Kernel-checked statement separated from validated edge contract.
  New conservative structural shape checker
  (`classify_statement_contract`, recursive-descent parser over the
  statement text; no substring/name-mention anywhere in
  classification).  A relation-specific class requires a replayed
  proof *and* a shape matching the claimed contract, kind and shape in
  agreement: `iff` = `[∀ telescope,] L args ↔ R args`;
  `propositional` = `[∀ telescope,] L args = R args`;
  `separating` = `[∀/∃ binders,] L args ∧ ¬ R args` (either order,
  identical argument ASTs; the pilot adjudication form, e.g.
  `ConstantOnFibers args ∧ ¬ Factors args`); `conditional` =
  implication whose antecedents (conjunction flattened) are exactly the
  recorded hypotheses as ASTs and whose conclusion is an Eq/Iff/
  separating/And-of-both shape; `rfl` is the generated
  `@L = @R := rfl`, valid by construction.
- A proved statement whose shape does not match is recorded as new
  class `kernel-checked-statement` with `edge_promoted=False`,
  `validated_edge_contract=None`, `statement_evidence` retained
  (proof/owner/axioms kept), coarse `evidence=UNRESOLVED`
  (`schemas.CLASS_TO_EVIDENCE` entry added).  It does not block a later
  proved+validated attempt.  Attempt rows carry `contract_validated`,
  `contract_shape`, `contract_detail`.
- Conservative fences: differing argument terms, short names relying
  on `open`, `L ≠ R` as separation, and unparseable/opaque constructs
  (tactics, `let`/`fun`/`match`, exotic notation) never validate; they
  demote to `kernel-checked-statement` if proved.  Shape is checked on
  the statement as written, not on the elaborated term, so
  notation that elaborates to a contract shape but is not written as
  one also demotes (safe direction).

Fix, env digest (`compute_env_digest`, manifest schema
`aleph_ir.env_fingerprint/v2`):
- `env_digest` is now explicitly a *partial* replay fingerprint:
  alias field `env_partial_fingerprint`, `env_fingerprint_kind=
  "partial-replay-fingerprint"`, `env_provenance_binding_use=
  "prohibited"` on every row and in CLI output;
  `VerifyResult.env_manifest` / `--env-manifest-out` carry the manifest.
- Manifest binds: toolchain string; compiler executable path, real
  path, size, SHA-256 of contents; preamble hash; cwd (subprocess
  cwd), process cwd, effective `LEAN_PATH` value, recorded
  `LEAN_*`/loader env vars, ordered search roots (`LEAN_PATH` entries
  resolved against cwd, then compiler libdir derived from the
  executable); and for direct imports + implicit `Init` + transitive
  closure discovered from module sources (header import parsing,
  `public`/`private` prefixes, quoted components): resolved artifact
  path, `.olean` SHA-256/size, `.ilean`/`.olean.private`/
  `.olean.server` companions, source path/hash.  Unresolved modules
  are listed, never guessed.
- Completeness cannot be guaranteed and is labelled as such
  (`completeness.complete=false`, gaps enumerated): shared libraries
  not hashed; unrecorded env vars; elaboration-time IO; implicit
  `Init` artifact hashed but its closure not enumerated (explicit
  `import Init` enumerates it, at prelude-hashing cost); `.olean`-only
  modules contribute their artifact but not transitive imports;
  located source not verified to be the `.olean`'s source; shim
  executables may leave the libdir unresolved.  The fingerprint must
  not be used as a provenance binding.

Contract changes (existing tests updated):
- `test_axiom_capture_classical_choice`: `∃ n, Synth.P n ∧ Synth.Q n`
  is not an Eq between the declarations, so class
  `proved-propositional` → `kernel-checked-statement`
  (`edge_promoted=False`); axiom capture unchanged.
- `test_unsafe_names_and_admissions_rejected`: `True ↔ True` labelled
  `iff` is no longer a validation `ValueError`; it kernel-checks and
  demotes (covered in slice B tests).  Conditional-without-hypotheses
  still raises (missing recorded metadata, not a shape mismatch).
- Concurrent slice D e2e fixture adapted its separating check from
  `Aleph.Rank ≠ Math.Rank` to the separating-instance form (see slice
  D addendum above); no slice B change needed there.

Acceptance tests added (`tests/test_remediation_slice_b.py`, 14 tests):
1. Shape checker: `And.intro` counterexample shape rejected; genuine
   Iff/Eq/separating (concrete, `∃`, pilot form) validate; near
   misses (kind/shape disagreement, differing args, same decl both
   sides, irrelevant name-mention, `≠`, opaque constructs) do not;
   conditional requires exactly the recorded hypotheses.
2. With real Lean 4.35.0 compiles: counterexample labelled
   `separating` → `kernel-checked-statement`, `edge_promoted=False`,
   evidence UNRESOLVED, proof retained; genuine rfl, Iff, separating
   instance, and Eq-propositional still promote to their classes;
   demoted attempt does not block a later validated one; unrelated
   statement demotes instead of raising.
3. Env fingerprint: transitive artifact change (`DepB` recompiled,
   direct import `MidA` unchanged in intent) changes the digest, same
   env reproduces it; compiler executable contents bind the digest;
   manifest/row labelling, cwd, `LEAN_PATH` value, unresolved-module
   recording, quoted-module path mapping.

Test evidence (2026-12-13, Lean 4.35.0):
- `python3 -m unittest tests.test_remediation_slice_b
  tests.test_verify_obstruction_refine`: 40 tests, OK, exit 0.
- Full suite `python3 -m unittest discover -s tests`: 133 tests, OK,
  exit 0.  (One transient failure in concurrent slice D's e2e test
  during its adaptation; re-run of that test and then the full suite
  passed.)
- CLI smoke (`python3 -m aleph_ir.verify … --env-manifest-out …`):
  exit 0, partial-fingerprint labelling in output and manifest.

Files changed (slice B): `aleph_ir/verify.py`,
`aleph_ir/schemas.py` (one mapping entry), `README.md`,
`tests/test_verify_obstruction_refine.py` (two contract updates),
`tests/test_remediation_slice_b.py` (new), `REMEDIATION_LOG.md`
(this entry).  Not pushed.  AuthorityEffect: None.

## MUSE-IR-003 (second review)
Reproduced first (real Lean 4.35.0): vacuous iff, vacuous separation,
specialized agreement all promoted pre-fix. Fixes: elaborated-proposition
contract validation (ExportIR --env-query, surface parser prefilter),
scope classes; inventory deletion reconciliation + unbounded immediate
invalidation/bounded reprocessing; index schema v3 content-addressed
evidence identity, FK/lifecycle rejection, DAG child-key verification,
immutable module-build attempts; evidence levels + recorded-evidence
rename (lean-replay alias). Contract changes to prior tests: schema
version 2→3 (2 assertions), checked-edge theorem-name dedup (theorem
name attribute only). PR #1274 corpus evaluated with extracted Discovery
declarations (staged FiberDescent compile failure fenced). See
CLAIM_LEDGER IR-17..IR-21, PR1274_EVALUATION.md.
