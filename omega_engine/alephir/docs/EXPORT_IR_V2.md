# `export-ir-v2` — declaration record and receipt contract

AuthorityEffect: None.

Producer: `fm/lean/AlephIR/ExportIR.lean`, run as the compiled Lake executable
`aleph-export-ir` (production) or as `lean --run AlephIR/ExportIR.lean`
(compatibility and parity only; same source, same output except
`provenance.exporter_mode`).  Introduced by ALEPHIR_REFACTOR_002.

Consumer helpers: `aleph_ir/domain/export_ir_v2.py` (records),
`aleph_ir/domain/export_receipt.py` (receipts),
`aleph_ir/infrastructure/export_ir_exe.py` (locating the exporter, recomputing
provenance digests).

## Modes

| mode | how | census | attributes |
|---|---|---|---|
| environment | `--pairs M F ...`, `--env-query` | collected (`Lean.collectAxioms`) | queried |
| scan | `--scan-only`, file mode, or `--env-or-scan` after an import failure | `not-collected-scan-mode` | `not-queried` |

Environment mode imports the requested modules with `importModules`
(`OLeanLevel.private`, `loadExts := false`: no extension initializer runs) and
`setExporting false`.  The `.olean` that Lean loads for module `M` must be the
file `F` given for it (same real path), else that pair fails with
`failed-module-path-mismatch`.

## Record (one JSON object per line on stdout)

Required in every v2 record (`V2_REQUIRED_FIELDS`):

| field | meaning |
|---|---|
| `schema_version` | `2` |
| `schema` | `"export-ir-v2"` |
| `module`, `source_file`, `name` | identity; `name` is `Name.toString` |
| `kind` | `def theorem axiom opaque inductive ctor recursor quot` |
| `kind_status` | `extracted` or `public-stub-unresolved` (see below) |
| `is_private_name` | `isPrivateName` |
| `level_params` | universe parameter names, in order |
| `type_tree`, `body_tree` | tree encoding (unchanged from v1); `body_tree` null unless `body_status = extracted` |
| `body_status` | `extracted`, `omitted-policy` (theorem without `--include-proofs`), `omitted-budget` (`--max-body-nodes`), `not-applicable` (no value: axiom, inductive, ctor, recursor, quot), `unavailable` (public stub) |
| `type_binders`, `body_binders` | `[name, binder_kind]` in tree pre-order |
| `deps_type`, `deps_body` | direct constants of the type / of the emitted body (v1 fields) |
| `deps_value` + `deps_value_status` | direct constants of the value even when the body is omitted; status `complete`, `not-applicable`, `unavailable` |
| `deps_rules` | direct constants of recursor rule right-hand sides |
| `deps_direct` | union of the three above |
| `is_unsafe`, `safety` | `safe` / `unsafe` / `partial` |
| `reducibility_hints` | definitions: `{kind: opaque|abbrev|regular, height}`; else null |
| `mutual_group` | `all` of the declaration's mutual block, or null |
| `axiom_census` | see below |
| `attributes` | see below |
| `tree_stats` | per tree: `nodes`, `max_depth`, `mdata_erased`, `fvars`, `mvars` |
| `extra` | v1 kind-specific data plus inductive `num_nested`/`is_reflexive`, ctor/recursor `is_unsafe`, recursor `rules[].rhs`, `rhs_binders`, `rhs_deps`, `module_private_checked`, `body_omitted_reason` |

Proof-term `Expr.mdata` is erased (counted in `tree_stats`).  Binder names are
kept outside the trees.  Shared subterms are expanded (tree, not DAG).

### `kind_status = public-stub-unresolved`

A module-system file (`module` keyword) stores theorems and non-exposed
definitions in its `.olean` as `axiomInfo` stubs; the real declaration is in
`.olean.private`.  Scan mode without that shard cannot tell a real axiom from a
stub, so it emits `kind: "axiom"`, `kind_status: "public-stub-unresolved"`,
`body_status: "unavailable"`, `deps_value_status: "unavailable"`.  Consumers
must read such a record as kind `"unresolved"` (`consumer_kind`), never as an
axiom.  Environment mode never emits it (it loads the private shard).

### `axiom_census`

| field | meaning |
|---|---|
| `direct_syntactic_deps` (+ `_status`) | `deps_direct` restated |
| `direct_axiom_deps` (+ `_status`) | the direct deps that are axioms in the loaded environment |
| `missing_direct_deps` | direct deps absent from the environment |
| `transitive_axioms` | `collectAxioms`, sorted; null when not collected |
| `transitive_status` | `collected`, `incomplete-missing-constants`, `not-collected-scan-mode` |
| `missing_transitive_constants` | constants the closure needed but could not find |
| `transitive_method` | how it was computed |

Scan mode reads kinds from the module's own shards, private shard first: a
public `axiomInfo` stub never overwrites the private theorem or definition of
the same name.  `direct_axiom_deps_status` is `module-local-complete`,
`module-local-only` (some deps lie outside the module, counted in
`direct_deps_outside_module`), or `module-local-stubs-unresolved`; the last
means some deps are public stubs with no private shard, listed in
`unresolved_direct_deps` and never in `direct_axiom_deps`.

Only `transitive_status = collected` is authority (`transitive_axioms()`
refuses otherwise).  Axiom identity is the full `Name`: `Fake.propext` is not
`propext`; no textual abbreviation authorizes an axiom.

### `attributes`

`status` is `queried` (environment mode) or `not-queried` (scan mode).  When
queried: `simp` (entries per simp set, with priority, post, rfl, inv and the
unfold forms), `instance` (class, priority, attribute kind), `coe`
(`CoeFnInfo`), `coe_decl`, `ext`, `reducibility`, `reducible`, `irreducible`,
`reducibility_entries`, `simp_sets_queried`, and `not_queried` (what this
executable cannot see: user attributes and simp sets registered by code not
linked into it, and local attributes, which are never stored).  Entries are
kept as recorded, one per entry, not deduplicated.  An empty list under
`queried` means absent; `not-queried` means unknown.

## Receipt (one JSON object per requested artifact on stderr)

`schema: "aleph_ir.export_receipt/v2"`, `kind: "export_receipt"`,
`record_schema: "export-ir-v2"`, plus the v1 fields (`requested_artifact`,
`compiler_identity`, `module_identity`, `module_identity_complete`,
`records_emitted`, `records_omitted`, `records_omitted_known`,
`filtering_policy`, `truncation`, `proof_body_policy`,
`theorem_body_is_extracted_proof`, `omitted_theorem_body_is_extracted_proof`,
`process_outcome`) and:

* `artifact_digest` + `artifact_digest_alg: "sha256"` — SHA-256 of the
  requested `.olean` (v1 used FNV-1a-64; that digest is gone);
* `extraction_mode` — `environment` or `scan`;
* `kind_counts`, `body_status_counts`;
* `module_imports` — the requested module's `ModuleData.imports`
  (`module`, `import_all`, `is_exported`, `is_meta`), in file order;
* `provenance` — `hash_alg`, `coverage`, `environment_authenticated` (false:
  only the requested modules' shards are hashed unless `--hash-all-loaded`;
  true only when that flag was given AND every listed shard was hashed, with no
  `read-failed` entry and no loaded module without a located `.olean`),
  `excluded`, `exporter_mode` (`native`/`interpreted`), `toolchain`
  (`lean_version`, `lean_githash`), `loaded_modules`, `loaded_module_count`, and
  `artifacts[]` with `module`, `role` (`olean`, `olean.server`,
  `olean.private`), `path`, `exists`, `loaded`, `sha256`, `bytes`,
  `hash_status` (`hashed`, `loaded-not-hashed`, `discovered-not-loaded`,
  `absent`, `read-failed`);
* `environment_error` / `environment_fallback` when `--env-or-scan` fell back;
* `timings` with `--timings`;
* `error` when `process_outcome` is not `emitted`.

`requested_artifact` is the `.olean` path the exporter loaded (for
`--env-query` too, so `artifact_digest` can be checked against it).

All consumers validate receipts with one function,
`aleph_ir/infrastructure/export_provenance.validate_receipt` (ALEPHIR_REFACTOR_002
F02).  **Inventory level** (default): schema, module identity, outcome,
truncation, requested path, `artifact_digest` recomputed from the file, the
module's `.olean` entry naming that file (loaded, hashed), every
`.olean.server`/`.olean.private` present on disk listed and hashed, no loaded
shard unhashed, every hashed entry equal to the file now.  This is partial
provenance: imports are identified by name.  **Authenticated level**: only a
receipt claiming `environment_authenticated: true` with coverage
`all-loaded-declaration-shards`, and only after every loaded module's shards
are recomputed here; a claim that fails is refused, not downgraded.
Snapshot reuse (`expr_dag`) keys on `artifact_set_digest`, the SHA-256 over all
present shards, so a changed private or server shard is a changed artifact.

## Shared expressions (`--shared-exprs`, `shared-dag/v1`, phase 10.1B)

With `--shared-exprs` each record carries its expressions as a table instead of
trees: `expr_encoding: "shared-dag/v1"`, `expr_nodes` (a list of nodes, each
the tree node with child positions replaced by indices of earlier nodes; binder
nodes carry the binder name last), `type_root`, `body_root` (or `null`), and
`type_tree: null`, `body_tree: null`. Nodes are shared when `Expr.equal`, so
the table is linear in distinct subterms: the GaussianIntegers proof line that
was 245 MB as a tree is 90 KB. A forward or self reference is refused.

| Reader | Behaviour |
|---|---|
| Rust `ingest` | interns the table directly; type expanded for statement keys (refused past 2^20 nodes); exact key streamed from the table. Same nodes, keys, deps and signatures as the tree record (T100: all 10,257 equal) |
| Rust `normal-forms`, `axiom-census`, `audit` | read a tree view (`shared-dag/v1:tree-view`): type expanded; a theorem's proof stays in the table (`body_tree: null`, `body_tree_view: in-table`, `body_tree_nodes`) |
| Rust `shared-correspondence` | checks a shared export against a tree export of the same module (expansion byte-equal) |
| Python `export_ir_v2` | refuses shared records (Rust only) |

`SharedView::merkle_sha256` (`expr-merkle/v1`) is a layout-independent content
address used for acquisition references. Equal hashes name a candidate only;
identity stays `Expr.equal`.

## Compatibility

* v1 record fields keep their names and meaning; on the Mark module the native
  v2 export equals the v1 interpreted export on `kind`, `level_params`,
  `type_tree`, `body_tree`, `type_binders`, `body_binders`, `deps_type`,
  `deps_body`.
* `check_record_schema` (Python) and `domain::export_record::check_record_schema`
  (Rust) implement one contract, tested against the same cases file
  (`tests/fixtures/export_ir_v2/schema_contract_cases.json`): a non-integer
  `schema_version` (string, float, boolean, null) is refused; a missing version
  means v1 only when the record has no v2 field (`schema`, `kind_status`,
  `axiom_census`); v2 records need every required field with its JSON type,
  known `kind`/`kind_status`/`body_status`/`deps_value_status`/`safety`/
  `transitive_status`, and the cross-field rules (`body_tree` present iff
  `body_status = extracted`; a public stub is `kind = axiom` with
  `body_status = unavailable`; `is_unsafe` iff `safety = unsafe`; a collected
  census carries a list of names; a scan census carries none).  The Rust ingest (`corpus_ops.rs`) refuses
  `schema_version > 2` and stores a public stub as kind `unresolved`.
* `DeclRecord.from_json` keeps every v2 field it has no slot for in
  `export_v2`; the production archive lists the v2 fields it does not archive
  under `not_archived_v2_fields`.
* Python's `json` needs `sys.setrecursionlimit` above the tree depth for very
  deep records; the Rust ingest's JSON depth limit is 2048 by default
  (`max_expr_depth + 16` when set).
* An `.olean` is readable only by its own toolchain.  The native executable is
  built with `fm/lean/lean-toolchain`; other toolchains run the interpreted
  source under their own `lean`, recorded as `exporter_mode: interpreted`.
