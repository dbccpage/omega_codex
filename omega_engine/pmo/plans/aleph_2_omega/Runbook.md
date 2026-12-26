# Omega Engine | Integration and migration runbook

**Delivery baseline · 26 December 2026 • Target · 1 January 2027 • Revision · 508e3cfb5d48b74302870a6e5fce747f1e15b665**

## 1. Delivery decision

Start with the running v0 line. Restore a repeatable build, repair the paths used to retrieve evidence, then move ownership one capability at a time. Keep the existing mathematics as the baseline. A migration must preserve its statement, hypotheses, status and behavior. Reopen only discrepancies encountered during transfer.

The first acceptance demonstration follows your ANA-008 example. A reviewer selects a manuscript claim, reads its terms and open limitations, follows the stable DAG ID to the shared Lean declaration and the applicable Rust check, and replays a bounded result through v0. The reviewer can repeat the exercise without the author present. A paper claim that outruns the fixture must stay visibly open. Repeat with SymbolGame and the teaching exercise to demonstrate reuse.

**Release recommendation today — continue integration.** The offline engine and adapter tests passed with patch 01. End-to-end evidence retrieval, database reconstruction, production Rust bindings and recovery are outstanding. January 1 is the MVP decision date. Keep every remaining migration on the register with its own exit criteria. Schedule estimates below assume parallel owners and access to the local databases. No staffing or throughput commitments were supplied.

## 2. Work already executed

| Control | Evidence at the pinned base | Decision |
|---|---|---|
| Repository | 312,622 regular files. All nine requested subtrees matched their seven historical pins by relative path and blob. See historical-comparison.csv. | Use one working checkout. Retain historical references. |
| Atlas | 40 ANA directories. 108 candidate folders identified by filenames including ledgers and change logs. Zero complete five-file sets at base. | Editorial lead classifies candidates and discovers unmarked papers by reviewing the remaining programs. These are not 108 confirmed papers. |
| Graph | 4,802 distinct nodes, 11,231 edges, no cycles or missing endpoints. Taxonomy ID sets agree. Manifest counts agree. Its recorded migration input hash differs from today's JSON. | Compare edition contents and generation history before regeneration. A historical hash difference alone does not establish corruption. |
| Locators | 813 node Lean paths, 365 inventory source paths, 155 Rust module values and 54 Rust check entries missed literal lookup. All tested receipt paths resolved. | Reconcile 1,387 field occurrences through relocation tables. Count repeated references separately from distinct files. Never rewrite a historical receipt to clear the queue. |
| Duplication | Lean has 4,586 paths beyond one per identical blob. Rust has 689. Python has 1,128. | Review consumers, imports, licenses and deposits first. Blank modules, fixtures, vendored files and intentionally scoped copies count too. |
| Engine | E0004 in ablation.rs omitted ObligationOpen. Patch 01 keeps the four previous indices, adds a fifth tally and report column, and tests it. Engine 177 passed, adapter 4 passed. | Check external consumers of the public array length and Markdown columns before adoption. The adapter is a binary. Its first library-only invocation was invalid and was superseded by the complete package run. |
| Navigation | Patch 02 updates DAG entry links and counts, indexes ANA-006 packages 000–005 and preserves 65 unresolved link occurrences as text. | Review historical destinations individually. Keep the 003 Bell manuscript distinct from the unrelated missing 036 path. |
| Paper pilot | Patch 03 adds both requested YAML maps beside the original PO-000 files. TFQ-0600 records PO000-A1 and PO000-A2. The ledger uses A1 and A2 at lines 134–135. | Partial coverage only. Do not promote a model witness to the entire claim. |

The three patches are independent local review units. No remote updates, source retirement, database mutation, live provider calls or new Lean builds were performed. See the logs, baseline.json and CSVs. The inventory reads committed HEAD and deliberately excludes pending patches.

## 3. Delivery calendar and ownership

The 50 packages in work-register.csv cover Prompts 1–6 and N. Start today with B02, B03, A02, D01 and D02. Assign a named person against each role in work-register.csv at kickoff. The accountable role accepts the output. A different reviewer replays the evidence. The PM controls sequence, exceptions and the release record. Only the sponsor changes scope, accepts residual release risk or resolves conflicting product behavior.

| Window | Critical work | Parallel work | Exit |
|---|---|---|---|
| Dec 26 | Reproduce engine, graph and ownership inventory. Review patches 01–03. | Secure read-only access to both database editions. Freeze external fixture and deposit manifests. | Versioned test receipts and an explicit blocker list. |
| Dec 27 | Confirm PO-000 alias, A1/A2 terms, current owners and historical path resolution. | Compare graph projection, shards and database schema. Inventory SymbolGame and ANA-006 sources. | One reviewed claim path in each direction and reproducible failure cases. |
| Dec 28 | Implement one production Rust witness in the selected existing crate. Bind the Lean and Rust maps to that same bounded demand. | Test reconstruction in a disposable database. Establish legacy-to-current aliases before moving names. | A clean checkout reruns the same witness. Neither an old path nor an unsupported claim gains coverage. |
| Dec 29 | Integrate the witness with v0 and the SymbolGame request and result types. | Roll out paper conventions in small batches and compare CogOps interfaces. | Replay succeeds through the engine with fixed inputs. Missing evidence is reported. |
| Dec 30 | Exercise Moscow orchestration, authorized review and a correction followed by a replay. | Rehearse interrupted migration and recovery. Trial a second paper and teaching example. | Independent operator can recover the prior edition and reproduce the outcome. |
| Dec 31 | Freeze the candidate, rerun affected tests, reconcile outstanding blockers and publish the evidence package internally for review. | Complete rollback rehearsal and record unresolved migration scope. | Independent sign-off, no silent skipped checks. |
| Jan 1 | Sponsor decides accept, hold or accept a named subset. | Reforecast every unfinished work package with observed throughput. | Separate MVP, estate completion and reliability verdicts. |

If database access slips, continue the Git, Rust, editorial and fixture lanes. Mark database integration unverified. If an owner is unavailable, reduce concurrent batches. Never convert a missing gate into a pass. Track review hours per package in the first two batches and forecast remaining days from remaining reviewed units divided by accepted units per working day. Report ranges by package complexity.

## 4. Destination contract

Each active paper has exactly one authoring folder. Preserve the program ID, slug, manuscript title and subtitle independently. Read titles from the manuscript. Preserve nested editions. The target files are paper.md, paper_claim_ledger.md, paper_change_log.md, paper_lean_reference_map.yaml and paper_rust_reference_map.yaml. Keep published packages byte-stable. Where a deposit cannot change, create the maintained edition outside it and point back to the original revision and hashes.

Use the repository's five-field claim header and existing status vocabulary. Key a row by program, paper, edition and claim ID. Store historical aliases separately. A claim can have several DAG nodes or none yet. Record mappings as exact, conditional, limited example, counterexample, unresolved or inapplicable with reasons and owners. Require one explicit disposition per active claim in each map. Expand production bindings to include path, module or crate, symbol, terms, pinned revision, test or receipt and replay command. Resolve both directions. Reject missing IDs, duplicate keys, unknown symbols, outdated hashes, schema drift and a narrower witness marked as full coverage.

| Program | Atlas destination | Lean relative to fm/lean/OmegaEngine | Rust relative to src/omega_engine_v0 |
|---|---|---|---|
| OS | ANA-050-OEOS | OperatingSystem | os |
| Moscow | ANA-051-MOSCOW | Moscow | moscow |
| Woland | ANA-052-WOLAND | Moscow/Woland | moscow/woland |
| SymbolGame | ANA-053-SYMBOLGAME | Moscow/SymbolGame | moscow/symbol_game |
| Operads | ANA-054-OPERADS | Moscow/Operads | moscow/operads |
| EIS | ANA-055-EIS | Moscow/EIS | moscow/eis |
| PCIV | ANA-056-PCIV | Moscow/PCIV | moscow/pciv |
| CogOps | ANA-006-COGOPS | Moscow/CogOps | moscow/cogops |
| Government | Retain existing research IDs pending assigned program | Moscow/Govt | moscow/govt |

First migrate ANA-051-PFP-SYMGAME to ANA-053-SYMBOLGAME and ANA-998-WOLAND-RETINUE to ANA-052-WOLAND. Qualify legacy 051 by full slug and edition before creating ANA-051-MOSCOW. Never globally replace bare 051 or change deposited IDs. Preserve aliases for historical PFP names and version any public protocol change.

Shared Lean owners live in fm/lean/Aleph, Math, AlephIR, NormalForms and OmegaEngine. Shared executable mathematics belongs in src/math, with src/aleph and src/alephir as applicable. Retain the live v0_runtime adapter while verifying compatibility. Keep Python domain adapters in omega_engine and UI/API applications in apps. Rust owns active mechanized paper checks. Keep Python reference examples available for comparison until replacement passes. Preserve standard Cargo src layout unless a separate manifest trial proves the flatter arrangement works for all bins, libraries, tests and packaging.

## 5. Repeatable migration procedure

1. **Register.** Pin the source commit, dirty state, consumer list and original hashes. Read AGENTS.md and CONTRIBUTING.md. For a derivation use the existing atlas packet at the exact revision and record its terms, warnings and counterexamples. Assign the paper owner and reviewer.
2. **Classify.** Label every source as active, historical, published, generated, external, example, shim or unresolved. Use duplicates.csv for exact bytes. Compare declarations, imports, crate features, test coverage and behavior for differing bytes. Search inbound and external consumers. A zero-reference search does not prove retirement is safe.
3. **Map.** Use the five-file contract. Match ledger rows to manuscript sections and graph IDs. Preserve assumptions and open obligations. Route missing IDs through the DAG's own intake. Keep transfer evidence in the paper change log.
4. **Move behavior.** Implement or reuse the shared owner first. Copy once for required mirror comparisons, verify hashes and mark the staging copy generated and read-only. Switch imports, Lake roots, Cargo paths, CI, Python entry points, documentation and all consumers together. Use a forwarding import when compatibility requires it. Permit one editable implementation.
5. **Verify.** Run the smallest relevant pinned build, compare theorem statement, imports and axiom footprint, execute Rust positive and negative cases, and replay the consumer. Compare previous and new outputs on the same cases. Run one heavy build at a time and reuse identical receipts. Record every difference.
6. **Retire.** Demonstrate zero unexplained consumers, recoverable prior bytes, complete ledger and successful clean replay without the old implementation. Archive historical prose by source ID and revision. Apply retirement as its own reviewed change under preservation rules. Remove obsolete editable mirrors only after that change clears. No bulk deletion.
7. **Recover.** Stop new writes to the affected edition on failure. Restore the prior consumer routing and prior committed projection, replay a known result, compare hashes and reconcile intervening records before reopening. Preserve the failing input as an antibody regression and log any reusable correction as an operad.

## 6. Graph, database and retrieval procedure

Call dag/v2 the Sharded Derivation Graph Store immediately. Its README documents receipt-bound paths. Preserve them until a versioned migration demonstrates old and new receipt replay. Inventory DAG JSON, shard nodes and edges, TSV taxonomy, derivation headers, source locators, terms and receipts. Separate logical identity from physical paths. Use a single derivation template with ID, statement, terms, dependencies, status, witness, excluded inference, source locators and change history. Generate views from one reviewed edition. Do not run the stale bare build_dag command.

Run postgres-readonly.sql in OMEGA_CODEX and omega_library separately. Record schema, indexes, installed vector extension, edition keys and constraints. Use an isolated database to import one pinned edition twice. Compare sorted node IDs, typed edge tuples including multiplicity, terms, artifact records and receipts. Export, rebuild and compare again. Test duplicate IDs, a missing endpoint, wrong edition and interrupted publication. Promote only after equality and recovery. Sync committed editions using the existing omega_memory.py sync-dag workflow.

Use PGVector to find candidates. Resolve each result by revision, ID and exact source span before using it as evidence. Test exact-ID, paraphrased and deliberately misleading queries against known answers. Record query ID, retrieved IDs, edition, packet digest, what reached model context and what was cited. If historical logs lack these fields, mark prior use unknown. Keep credentials and private prompt text out of logs.

## 7. Integration and acceptance matrix

| Test | Positive case | Failure case and expected result | Required evidence |
|---|---|---|---|
| I01 · Atlas | PO-000 A1 and A2 resolve to TFQ-0600 with the correct narrower scope. | Treat the finite case as proving the analytic claim. Reject the coverage change. | Two maps, parsed ledger and validator output. |
| I02 · Graph | Read the same claim from JSON, shards, taxonomy and PostgreSQL. | Wrong edition or dangling edge stops publication. | Sorted comparison, import log and restored edition. |
| I03 · Lean | Resolve theorem names and exact source through the relocation chain. | Changed bytes invalidate reuse of a receipt. | Pinned receipt and import/axiom summary. |
| I04 · Rust | The same four Boolean states reproduce the registered result through the selected owner. | Change the expected residual and verify failure. | Production crate test, independent fixture and result diff. |
| I05 · SymbolGame | A small YAML request parses to a typed response and supports a second round. | Missing field, invalid response or exhausted budget yields a typed failure with no fabricated result. | Wire fixtures, exact parser transcript and replay. |
| I06 · Woland | A failed exercise creates a candidate correction. An independent check accepts it on a held-out case. | A memorized answer fails transfer. The previous accepted revision remains active. | Operad, EIS finding, PCIV version, DDC tape and held-out outcome. |
| I07 · Government | Valid evidence and separate authorization permit a synthetic administrative change. | Evidence alone, revoked permission or a duplicate request cannot authorize a second change. | Before and after records and reason codes. |
| I08 · Recovery | Restart after a simulated interruption and reconcile once. | Lost acknowledgment, interrupted ledger/checkpoint update and conflicting versions leave a visible unresolved state. | Recovery transcript, unchanged prior edition, no double write. |
| I09 · Application | CLI and one UI/API client obtain the same typed result. | Database or provider unavailable gives an explicit unavailable result. | Versioned contract test and prior-client replay. |
| I10 · Reality | A reviewer repeats a bounded physical-science or mathematics task with independently sourced expected data. | An out-of-domain input or missing observation stays open. | Data provenance, units, tolerances, prediction and observation recorded separately. |

**Release meeting.** Review each test as passed, failed, blocked or out of scope with rationale. A known false approval, unrecoverable write, silent claim promotion or broken existing v0 workflow blocks the affected release. A passing standalone test does not close an integration row. Preserve original and corrected results. Report latency, valid completions, incorrect approvals, false refusals, unresolved cases, availability and replay agreement separately. Four nines is a target requiring a named metric, workload, time window and evidence. These 181 package tests supply regression evidence only.

**Daily PM procedure.** Start with the dependency register. Select only ready work. At midday resolve collisions or assign a dated exception. At day end record revision, changed files, tests passed/failed/skipped, blocker owner, residual risk and rollback reference. Compare new duplicate groups and stale locators to the pinned baseline. Close a package only on reviewable output and independent replay. Reopen a closed item when a relevant source, dependency, contract or result changes.

## 8. Research work that runs alongside delivery

**AlephIR.** Extract the claims from ANA-000 docs, levels, images, manuscript, ledger, changelog and historical archive. Join these to fm/lean/AlephIR, fm/lean/NormalForms, ANA-051 normal forms, omega_engine_one_aleph_ir and src/alephir. Fix the input language and observable output for each claim. Trace normalization, interpretation, emitted representation and runtime behavior on shared fixtures. Compare a direct Lean compilation experiment with the current Rust execution path on the same inputs and error cases. Record time, memory, toolchain and observable differences. Adopt direct compilation only after parity, packaging and rollback. Keep this experiment independent of the v0 release.

**Pedagogy.** Prepare a short paper from experiments/pedagogy. Trace Ortega y Gasset's distinction between transmitting culture, professional preparation and research in Mission of the University, and Barzun's treatment of the teacher's craft in Teacher in America, to verified editions and pages. Label the Aleph interpretation separately. Ask what a university promises, what teachers select and demonstrate, what a learner can independently reconstruct and how an institution checks transfer. Pilot a lesson on retraction using a worked example, student prediction, error diagnosis, revised explanation and an unseen example after a delay. Compare performance with a fixed explanation. A memorized response earns no transfer credit. Record failed attempts, correction costs and later independent outcomes. Feed reviewed improvements to the teaching workflow. Keep source interpretation, model correspondence and observed learning distinct.

**CogOps and government.** Follow C01–C14 in work-register.csv. Use the two prior Moscow reviews as defect inputs and preserve the existing authority boundaries. Inventory published or restricted materials without loading them into runtime. Use synthetic teaching and administrative cases for integration. Keep narrative, research evidence, policy and actual execution distinguishable. Preserve frozen editions. Record where a source is absent instead of manufacturing its successor.

## 9. Package handoff

Run these from a clean checkout at the baseline, with the extracted package directory in PMO. In the provided workspace the patches are already applied to the sparse checkout under scratch/omega_codex. Do not apply twice.

```sh
git rev-parse HEAD
git apply --check "$PMO"/0*.patch
git apply "$PMO"/0*.patch
git diff --check
cargo test --offline --locked --manifest-path src/omega_engine_v0/Cargo.toml
cargo test --offline --locked --manifest-path src/omega_engine_v0_runtime/Cargo.toml
rustc --edition=2021 --test code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs -o "$PMO/po-test"
"$PMO/po-test"
python "$PMO/verify.py"
```

Rust 1.91.1 was used locally. The standalone test has no dependency on the large workspace. verify.py requires PyYAML. inventory.py and history.py use the Python standard library and Git. Run them from a separate copy of this kit to preserve the original baseline. history.py requires the seven pinned commits locally. Reviewed and uncommitted changes can be unwound in an otherwise clean test checkout using git apply -R --check first, then reversing only the corresponding patch. For a merged release use reviewed revert changes, leaving evidence intact.
