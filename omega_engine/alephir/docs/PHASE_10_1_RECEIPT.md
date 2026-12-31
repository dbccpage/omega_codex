# AlephIR phase 10.1 receipt: bounded memory, acquisition, training-data readiness

AuthorityEffect: None. Every number below comes from a command run in the cloud box
(4 cores, 15 GiB, Lean 4.35.0, rustc 1.100.1, Python 3.13) on 2026-12-31. The scratch
trial directory is not in the repository; the commands are given so the runs can be
repeated.

## Baseline (preserved, not rerun)

Original trial: PR 1876 head `9229a5ec`, schema v5, Lean 4.35.0, 100 seeds (94 build,
6 fail), 124-module import closure, 10,257 declarations. Artifacts in the project files
`alephir_trial_100/`, unchanged, SHA-256 prefixes:

| File | SHA-256 |
|---|---|
| REPORT.md | `1fb6dfca…a16` |
| audit_T100.md | `c0a64b7e…56a5` |
| cross_theorem_dups.json | `7bb9468e…d443` |
| DupCheck.lean | `e91b6c10…49c2` |
| dupcheck.txt | `9e493a63…09bc` |
| lakefile.toml | `9147cdf5…3d6` |
| mkproj.py | `82b6619e…999` |
| run_t10.py | `9d4fe1e0…eb05` |
| seeds_failed.txt | `0113f79d…837` |

The T100 project was rebuilt from `9229a5ec` sources (`corpus_manifest.tsv`, 124 rows,
source SHA-256 per module; CodeArena restored after the T11 edit). Differences from the
original run: the code under test (this branch), the cloud box, and in T10 the driver
paths only (`run_t10.py` with `REPO` and the module-list path changed, nothing else).
`DupCheck.lean` was reviewed, not promoted; the independent check used here is a second
file (`DupCheckKernelV2.lean`, 57 `KSAME`, all `structural=true`).

## T01 to T12 at 2 GiB (`--max-memory 2G`, the default)

| Trial | Original | Now | Correspondence |
|---|---|---|---|
| T01 ingest (tree corpus, 212 MB) | rc 0, 58 s, 741,456 nodes / 10,058,867 visits, DB 496 MB | rc 0, 64.8 s, peak RSS 0.71 GB (Rust heap 348 MB), same counts, DB 496,365,568 B | identical counts |
| T01 ingest (shared corpus, 57 MB) | n/a | rc 0, 23–31 s, peak 0.37 GB, DB 341 MB, 1,253,144 visits | every node, exact/type/skeleton key, head, dependency and structural signature equal to the tree ingest (after the fix below) |
| T02 audit, 124 modules | rc 0, 209 s | rc 0, 82.6 s (before the census fix), tree peak 0.97 GB, temp disk 125 MB | 124/124 exported, build check `current`, 10,257 declarations |
| T03 interrupted ingest | killed with 4,000 pending, resume to same digest | killed at 25 s with 4,000 pending (generation `open`); resume: 6,257 inserted + 4,000 reused, digest `39d2f396…1de8` = T01 | identical |
| T04 exact clusters | 701 | 701 | identical |
| T05 normal forms | 124 calls, 36 s; 701 L2a, 2 beyond key, 15 L2b | one call `--jsonl` 124 files, 35.0 s; 701 / 2 / 15; shared input gives the same payload | identical |
| T06 kernel-backed verification | **BREAK**: OOM at 13.6 GB (K=50), allocation failure under 10 GB (K=1) | K=50 rc 0, 115.8 s, process-tree peak 2.56 GB summed VmRSS (largest child 2.08 GB), temp disk 153 MB; after the census fix 64.3 s, and 66 s with cgroup peak 1.14 GB inside an OS-enforced 2 GiB cgroup | 45/45 baseline groups found (97 members), 57/57 pairs bound and promoted, 57/57 agree with the independent check |
| T07 axiom census | 10,257 standard-only, 3 ambiguous, 2,861 missing, 0 disagreements | 9.4 s, same | identical |
| T08 schema mining | 173 s, 154 schemas, held-out 935/1,261 (74%), archive+decoder 129,297 B vs DAG 129,180 B | 186.7 s, peak 0.95 GB, same numbers | identical |
| T09 statement reconstruction | 1,261/1,261, 56 twins | 1,261/1,261, 56 twins | identical |
| T10 blind replay | archive statements 1,255/1,261, archive proofs 1,093, record statements 1,670/1,721, record proofs 1,451/1,721; oracle-mismatch 1 | 1,256 / 1,094 / 1,670 / 1,451; oracle-mismatch 0; refusals mdata-erased 5 / 167 / 28 / 247, unsafe-definition 23 (record) | +1 statement, +1 proof (SubtypeImage repaired); rest identical |
| T11 incremental | 118 s, final-env pass re-exported everything | fresh 86.8 s; unchanged rerun 25.1 s (final-env reused); +1 theorem 66.0 s (1 exported, 123 reused, 10,258); restored 70.1 s (10,257) | freshness keyed on every input (test `final_env_key_misses_on_every_input_change`) |
| T12 accounting | see 10.1G below | | |

T02/T11 times were measured before the exporter census fix; T06 was measured both ways.

## 10.1A memory governance

See [MEMORY_CAP.md](MEMORY_CAP.md#phase-101a-what-the-cap-governs-and-what-it-does-not):
four notions of memory, what `--max-memory` enforces, the cap sweep (256M and 512M are
typed refusals, 1G/2G/4G and a 2 GiB cgroup give the same report digest), and the gap
that remains: parent RSS is not in the child-kill sum, so the OS-visible tree can exceed
the cap (T06 before the census fix: 2.56 GB summed VmRSS under a 2G cap; after it, 1.14 GB peak inside a 2 GiB cgroup).

## 10.1G compression accounting (T100, 124 modules, 10,257 declarations)

| # | Representation | Bytes | zstd -19 |
|---|---|---|---|
| 1 | Lean source (`.lean`, with proofs and comments) | 2,366,537 | — |
| 2 | Lean source, compressed | — | **464,680** |
| 3 | `.olean` | 60,190,296 | — |
| 4 | tree export, default records with proofs (`corpus100.jsonl`) | 212,199,660 | 2,768,349 |
| 4' | tree export, no proofs | 55,861,533 | 1,310,039 |
| 4'' | tree export, internal + proofs (old final-env pass) | 901,499,301 | — |
| 5 | shared export, with proofs | 57,105,761 | 4,176,043 |
| 5' | shared export, no proofs | 42,194,429 | 1,838,455 |
| 5'' | shared export, internal (current final-env pass) | 55,726,744 | — |
| 6 | expression DAG: 741,456 nodes for 10,058,867 tree visits (13.6x sharing); SQLite `expr_node` 179.6 MB + key index 62.1 MB; key-addressed node dump | 163,829,528 | — |
| 7 | that dump, compressed | — | 34,216,538 |
| 8 | schema archive, held-out (1,261 statements) | 242,605 | 122,750 |
| 9 | schema archive + decoder vs DAG baseline (held-out) | — | 129,297 vs 129,180 (loses by 117 B; the held-out `.lean` files compress to 106,055 in the original run) |
| 10 | SQLite database (tree ingest / shared ingest) | 496,365,568 / 341,086,208 | — |
| 11 | acquisition evidence (`relationships.jsonl`, `families.json`, manifest) | 5,736,046 | — |
| 12 | training dataset (five views + manifest) | 1,446,220 | — |

What this does and does not show:

* **Storage compression: none.** Compressed Lean source (0.46 MB) is smaller than every
  derived representation. The negative result stands.
* **Shared export vs tree export:** 3.7x smaller raw (57 MB vs 212 MB) and the 245 MB
  proof line becomes 90 KB, which is what makes ingestion and replay fit in 2 GiB. Under
  zstd the tree export is *smaller* (2.77 MB vs 4.18 MB): a general compressor finds the
  same repetition, and integer node references compress worse than repeated text. This is
  a memory and streaming result, not a storage result.
* **Structural sharing (13.6x)** and **schema coverage (74% of held-out statements)** are
  measurements of mathematical redundancy, not compression theorems.
* **Retrieval / proof reuse:** 50 verified families replace 9,348 all-pairs candidate
  edges with 1,333 representative edges; that is a search-cost result.

## Where the time goes (profile, per stage)

Method: `/proc` sampling every 100 ms of the whole process tree, CPU seconds per
executable (`utime+stime`), plus the exporter's own `--timings` and one callgrind run.

| Stage | Wall | Who | Verdict |
|---|---|---|---|
| `lake build`, clean, 124 modules | 27.5 s (90 CPU-s over 4 cores) | Lean compiler | Lean-bound. Only avoidable by not rebuilding. |
| Exporter: `importModules` of the closure | 0.13–0.16 s per process | Lean | Lean-bound and negligible. |
| Exporter: transitive axiom census | **26 s of a 34 s export** before; ~0 after | ours (`collectAxioms` with an empty cache per declaration, extension not loaded) | **Fixed here**: `AxiomMemo` computes it once per run. Output byte-identical. One-process export 43.9 s → 17.3 s; per-module export 65.5 s → 43 s; T06 audit 117.9 s → 64.3 s. |
| Exporter: `--hash-all-loaded` provenance | 9–10.5 s per process | ours (SHA-256 of every loaded shard) | Fixable: cache by (path, size, mtime) or by lake trace. |
| Exporter: per-module processes (audit shards, T10) | ~0.3 s per module of fixed cost | ours (one process per module, re-import each time) | Fixable: batch modules per process (the final-env pass already does). |
| Exporter: record extraction + JSON | 2.5 s + 0.8 s for 10,257 records | ours | Fine. |
| Rust `normal-forms` | 15–17 s (shared input), 29 s (tree input) | ours | Fixable. Callgrind: 43% malloc/free, ~40% re-serializing `serde_json::Value` trees into new `Value`s, number handling through strings (`arbitrary_precision`). A typed or interned expression form would remove most of it. |
| Rust `ingest` | 64.8 s tree / 23–31 s shared | ours (JSON parse of 212 MB) | Mostly fixed by the shared format; the rest is parse cost. |
| Rust `mine-schemas` | 186.7 s, one core | ours | Fixable; largest single Rust step. Callgrind (12 train + 3 held-out modules): 39% re-encoding the archive per candidate (`schema_codec::encode`, cloning `Value`s and SipHash on nodes), ~45% malloc/free overall, 13% e-graph saturation. Incremental size deltas instead of full re-encoding, and a faster hasher, are the fixes. |
| Python verifier driver | 0.1 CPU-s | ours | Negligible. |
| Lean replay of the 57 T06 pairs | ~3 s | Lean kernel | Lean-bound, small. |
| T10 blind replay, 32 modules | 882 s wall, 887 CPU-s (profiled run) | see below | |

T10 by executable (`cpuprof`, run in `t0810p`, rc 0, sampled CPU-s; the 249 s gap to
the exact child total is processes shorter than one 100 ms sample, mostly the 2,472
`lean` invocations):

| Executable | CPU-s | Processes | Verdict |
|---|---:|---:|---|
| `aleph-blind-replay` (Lean program) | 413 | 160 | Lean elaboration and kernel replay, but ~2.6 s per process is mostly re-importing the environment. Ours to batch: one process per module instead of per target set. |
| `aleph-ir` (normal forms, schema mining, archive) | 165 | 2 | ours, see `normal-forms` and `mine-schemas` above |
| `lean` (short checks) | 29+ | 2,472 | Lean, but the process count is ours: one `lean` call per small check. Batch them. |
| `aleph-export-ir` | 24 | 119 | ours; one export per module (batch, as the final-env pass does) |
| Python driver | 7 | 1 | negligible |

Summary: of ~15 minutes, the Lean kernel's own work is a minority. Process start-up
and environment re-import (blind replay, `lean`, exporter) and Rust JSON handling
dominate, and all of it is ours to fix. Lean compilation (27.5 s) is not the bottleneck.

## Defects found and repaired in this phase (each with a regression witness)

| Defect | Witness |
|---|---|
| Tree proof export (245 MB line) breaks bounded ingestion and replay | `shared_expr` tests; `test_phase10_1_gaussian_shared.py`; `shared-correspondence` on GaussianIntegers: 284/284 records equal, largest line 245,256,236 → 90,239 B |
| Shared-record ingest keyed every declaration from a null type tree (found by the T01 rerun) | `corpus_ops::shared_and_tree_records_get_the_same_keys`, `shared_expr::streamed_exact_key_equals_tree_key` |
| Binding hashed theorem bodies (decl-identity) and blew memory | statement-only binding; T06 rerun |
| Cluster class hid theorem pairs behind abbrev aliases | `phase_10_1c_cluster_classes_rank_theorems_first` |
| A cap-stopped audit returned a partial answer with exit 0 | audit refuses `memory-cap-exceeded`; 512M sweep |
| Final-environment pass failed on every run ("exported twice") and never reused | `final_env_key_misses_on_every_input_change`; T11 |
| Racy olean window after `lake build` | export-pool waits past the racy window |
| SubtypeImage oracle mismatch: `instantiateLevelParams` simplified `max 1 (u+1)` | `test_phase10_1_level_rename.py` (exact statement verifies; really rewritten level still refused) |
| `--jsonl a b` read one file | `normal_forms_takes_several_files_after_one_jsonl_flag` |
| Ingest did not record which contract it read | `corpus_ops` contract assertions |
| Obstruction tasks admitted on their own say-so | `obstruction_tasks_need_their_log_and_the_same_revision` |
| Axiom census rewalked the import closure per declaration | byte-identical T100 exports before/after |

The six failed seeds are explicit defects with repair obligations
(`obstructions.jsonl`, task H): PrimitiveWitnessCompat (statement drift, type mismatch at
55:2), TransportObstruction (missing import: `OmegaCore`, `PrimitiveDifference`; the
original report named a missing olean), ResponsePrices and ReportCollisionCompat and
BoundaryWeights (import `Derivation.*` modules that do not exist), ReadingFClasses
(transitively through ResponsePrices).

## Review of PR 1901 (Jeremy, 2026-12-31): seven findings, all fixed

| # | Finding | Fix | Regression witness |
|---|---|---|---|
| P1 | relationship id omitted the endpoint names | id hashes both names and modules as well as both declaration identities. On T100 the old ids collided 3 times in 1,333; now 1,333 distinct | `relationship_ids_name_both_endpoints_and_members_are_deduplicated` |
| P1 | final-environment cache key saw only the listed `.olean` files | the pass runs with `--hash-all-loaded`; every shard listed (all three roles, present or absent, transitive imports and toolchain: 2,331 on T100) is stored with its SHA-256, and a hit re-hashes them all. A shard listed but not hashed means no caching. T100 K=0 audit: miss 82 s, hit 23 s, and creating one `.olean.private` turns a hit into a miss | `final_env_inputs_cover_private_companions_and_transitive_imports` |
| P2 | acquire required run-wide `bound` | per-pair: environment `bound` or `partly-bound` and neither closure mismatched (the audit's own rule) | `partly_bound_audits_keep_their_promoted_pairs` |
| P2 | two null statement references read as one exact statement | acquire refuses tree-encoded members (`expr-encoding-unsupported`); exact statement needs a real reference; an empty type key no longer joins leakage groups | `tree_encoded_members_are_refused` |
| P2 | ranking revocation checked only the verified tier | a revoked id in either tier revokes the row | `revoking_a_lower_tier_relationship_revokes_the_ranking_row` |
| P2 | shared exact-key hashing ignored the ingest deadline | the traversal asks the deadline every 4,096 expanded nodes; ingest stops with `max_time_ms` | `exact_key_stops_at_the_deadline` |
| P3 | repeated non-representative member gave two edges | one edge per distinct member, first occurrence order | same test as the first row |

The four acquire/dataset witnesses fail on the reviewed head 889bb4d4 and pass after
the fix. T100 rerun after the fix: acquire gives identical counts (1,333 edges, 57
verified, 50 families), now with unique ids; dataset gives identical task counts
(A 57, G 50, H 6 TRAINING_ELIGIBLE) and splits. Rust: lib 149 passed, 16 integration
targets 112 passed, each target run alone (`cargo test -j 2 --lib`, `--test <name>`).

## Second review of PR 1901 (Jeremy, 2026-12-31): five findings, all fixed

| # | Finding | Fix | Regression witness |
|---|---|---|---|
| P1 | source excerpts read the current file at the recorded lines | acquire binds each member to the audited source digest: the audit's `sync.sqlite`, accepted only when its `state_digest` equals the audit's `sync_state_digest` (it covers every source file's SHA-256). The dataset quotes source only from bytes with that digest; otherwise the excerpt is `{"omitted": reason}` and the verified row keeps its state | `source_excerpts_come_only_from_the_audited_bytes` |
| P1 | task H accepted any string category | closed table: the log must name the operation's module and show the category's diagnostic (`missing-module`, `missing-module:transitive`, `missing-import`, `type-mismatch` / `elaboration-failure:statement-drift`); any other category is not established. The row records `category_established_by_log` | `obstruction_labels_must_be_shown_by_their_log`, `obstruction_category_must_be_shown_by_the_log` |
| P2 | task A could name a definition | theorem clusters are represented by a theorem; task A needs theorem endpoints (a definition stays a presentation in task G). On T100 one cluster had a definition as representative (`PrimDiff.symmetric_no_equivariant_classifier`); its new theorem pair was checked by the independent kernel check (KSAME), so 57/57 still agree | `theorem_clusters_are_represented_by_a_theorem`, `theorem_recognition_names_theorems_only` |
| P2 | shared ingest skipped `--max-expr-depth` | the shared interner computes each root's height in the DAG and refuses past the limit, as the tree interner does (root at depth 0) | `shared_and_tree_interning_share_the_depth_limit` |
| P2 | concurrent dataset runs could mix files | output is staged in a private sibling directory and published with one rename, which fails onto a non-empty directory; a non-empty destination is refused up front | `concurrent_dataset_runs_publish_once` (four racing runs: one publishes, three get `dataset-exists`, files match the manifest, no staging left) |

T100 after the second review: re-audit K=50 rc 0, 57/57 promoted; acquire 1,333 edges, 57
verified, 57/57 independent agreement, 50 families, source binding `bound`; dataset
A 56, G 50, H 6 TRAINING_ELIGIBLE (A lost the two rows whose "existing theorem" was a
definition and gained the theorem pair), all six H categories established by their
logs, 55 of 56 task-A prompts carry a bound excerpt (one record has no declaration
range). Rust: lib 152 passed, 16 integration targets 116 passed, each run alone.

## Mathematical acquisition (T100)

`aleph-ir acquire` over the T06 audit: 1,333 representative edges (all-pairs would be
9,348). States: VERIFIED_RELATIONSHIP 57, VERIFICATION_PENDING 5, SEARCH_ONLY 1,271.
Relations: EXACT_STATEMENT 34, DEFINITIONALLY_EQUIVALENT_TYPE 7, COMPATIBILITY_ALIAS 55
(16 verified; theorems proved as `:= other`), STRUCTURAL_CANDIDATE 1,237;
REFUTED_RELATIONSHIP 0. 50 families, 107 members. Independent check 57/57 agree.
Byte-reproducible (two runs, same hashes). Heap peak 14.6 MB. No proof copied, nothing
deleted: consolidation candidates are the 55 aliases and the 50 families; removal is
"not licensed" without a trim certificate.

## Training data (T100)

`aleph-ir dataset`, seed `t100-phase-10.1`: A existing-theorem recognition 57, G
consolidation 50, H obstruction recognition 6, all TRAINING_ELIGIBLE; B–F empty with
reasons. Verification view: 57 eligible, 1,276 quarantined (relationship not verified).
Ranking and preference views empty with reasons. 698 leakage groups; family pairs across
splits 0 (25 if split by module). Content hashes reproducible; an existing dataset
directory is refused; an edited acquisition is refused.

## Verification

| Check | Command | Result |
|---|---|---|
| Rust, target by target | `cargo test -j 2 --lib`, `--bins`, `--test <each of 16>` | 254 passed, 0 failed |
| Python | `python3 -m pytest -q tests` (omega_engine/alephir) | 822 passed, 23 skipped, 1 xfailed, exit 0 |
| Exporter tests after the census fix | 9 exporter test files | 122 passed, 1 skipped |
| Review-1872 controls (F10 request_id) | `pytest tests/test_review_1872_controls.py` | 23 passed |
| Blind replay + level rename | `pytest tests/test_phase10_1_level_rename.py tests/test_phase10_blind_replay.py` | 26 passed |
| Lean builds | `lake build aleph-export-ir aleph-blind-replay` + T100 `lake build` | clean |
| Mutation (18 hand mutants: admission checks, leakage keys, split bounds, verdict mapping, acquire/dataset refusals, shared keys, merkle, family edges) | apply, `cargo test` (lib filters + r17), revert | 18/18 killed; one initial survivor (body-less shared exact key) killed by a new test |
| Not run | auto-oe-autop skill (a Woland-run close-out, no Woland run here); 1,000-module scale (out of scope until these gates pass) | |

## Gates

| Gate | Result | Evidence |
|---|---|---|
| G01 memory governance with explicit scope | PASS | MEMORY_CAP.md 10.1A; sweep; typed refusals |
| G02 bounded-memory shared export | PASS | shared-dag/v1; T01 shared ingest 0.37 GB |
| G03 GaussianIntegers regression | PASS | 245 MB → 90 KB line; regression test |
| G04 T06 under the target budget | PASS | T06 K=50 inside an OS-enforced 2 GiB cgroup (v1 memory controller, page cache charged): rc 0, cgroup peak 1,137,115,136 B, failcnt 0, oom_kill 0, 66 s, 701 clusters, 57/57 promoted; dossier equal to the uncapped run apart from paths and timings. (Before the census fix the summed-VmRSS tree peak was 2.56 GB.) |
| G05 correctly bound verification evidence | PASS | F10 fix verified (23/23); 57/57 bound to one manifest |
| G06 all 45 theorem groups preserved | PASS | 45/45 found |
| G07 independent type-equivalence checks | PASS | 57/57 KSAME agree |
| G08 acquisition records persisted, reproducible | PASS | byte-identical reruns |
| G09 training candidate export | PASS | five views, manifest |
| G10 task-specific admission tested | PASS | admission tests, H tests, 18/18 mutants |
| G11 family leakage controls tested | PASS | 0 family pairs across splits (25 by module); semantic leakage not established |
| G12 oracle mismatch | PASS | first divergence found and repaired; regression test; T10 oracle-mismatch 0 |
| G13 incremental freshness | PASS | key misses on every input change; T11 |
| G14 complete T100 comparison | PASS | table above |
| G15 committed and pushed | PASS | branch `claude/project-thread-ah6w8y` |

## Batch receipt (continuous acquisition and repair format)

T100 was an **analysis batch**: relationships were found, verified and preserved; no
redundant Aleph declaration was removed and no Aleph Lean defect was repaired. The
repairs in this phase are to AlephIR itself.

| Field | T100 |
|---|---|
| Files selected | 100 seeds (first 100 versioned Aleph modules) |
| Additional dependencies | 30 closure modules (124 compiled in total) |
| Compiled / failing | 124 compiled (94 seeds + 30 deps) / 6 seeds fail |
| Declarations extracted | 10,257 (kernel-checked environment, statement and dependency records) |
| Reused from earlier work | first batch; on an edit, 123 of 124 module exports and the final-environment pass are reused (T11) |
| Candidate relationships | 701 exact-key clusters → 1,333 representative edges |
| Independently verified | 57 kernel-definitional, 57/57 confirmed by a second Lean check |
| Redundancies actually removed | **0** (50 families and 55 compatibility aliases are consolidation candidates for owner review; removal is not licensed without a trim certificate) |
| Mathematical defects actually repaired | **0** (6 failing seeds diagnosed with repair obligations; 4 need `Derivation.*` modules that do not exist, 1 needs a statement decision, 1 an import) |
| Computational defects actually repaired | 12 in AlephIR (table above), each with a regression witness |
| Remaining obligations | 6 seeds; 5 pending verification; 1,271 search-only candidates |
| New operad / antibody candidates | 0 formal (no consumer wired here); the 12 defect witnesses are kept as regression tests |
| Admitted training records | 112 (A 56, G 50, H 6), after the second review; 113 before it |
| Machine time, whole pipeline | ≈ 22 min: build 27.5 s, audit with T06 verification 64 s, ingest 23–65 s, schema mining 187 s, blind replay of 32 held-out modules ~16 min |
| Peak memory | T06 K=50: 1.14 GB cgroup peak under an OS-enforced 2 GiB limit (2.56 GB summed VmRSS before the census fix); every other stage under 1 GB |
| Disk | audit temp 125–153 MB; exports 57 MB shared / 212 MB tree; DB 341–496 MB |
| Commit / push | branch `claude/project-thread-ah6w8y`, pushed |

**Where a "five-hour" batch goes.** The measured machine time of the whole T100 pipeline
is about 22 minutes, of which Lean compilation is under half a minute. The rest of a
multi-hour session is investigation, reruns after fixes, and reporting, not pipeline
compute. The two-hour target is therefore a question of how much repair a batch does,
not of raw throughput.

**Metrics (first batch).** M1 verified declarations acquired: 10,257 per ~22 min of
machine time. M2 redundancies eliminated: 0. M3 defects repaired: 0 mathematical, 12
computational. M4 reuse: unchanged rerun 25.1 s vs 86.8 s fresh; edit rerun reuses
123/124 module exports. M5 admitted training evidence: 112 records.

### Next batches (plan, not done in 10.1)

1. Turn the next batch into a **repair batch**: the 6 failing seeds (decide the
   statement drift; restore or retire the missing `Derivation.*` imports) and an owner
   decision on the 55 aliases and 50 families, with a dependency check before any
   removal.
2. Fix the measured bottlenecks that are ours, in order of wall time: blind-replay
   driver (one process per target where batching is possible), `mine-schemas`
   re-encoding, `normal-forms` `Value` cloning, `--hash-all-loaded` caching, one
   export process per module.
3. Keep evidence cumulative: each batch's acquisition merges into the next (same
   content addresses), so a later batch compares against everything already acquired
   instead of rediscovering it.

## Decision

**READY FOR PHASE 11.** All fifteen gates pass, including G04 (T06 K=50 inside an
OS-enforced 2 GiB cgroup, peak 1.14 GB). Limits that phase 11 inherits: the T100
dataset is small (112 TRAINING_ELIGIBLE task records: A 56, G 50, H 6); only
TRAINING_ELIGIBLE records may be trained on; quarantined candidates are preparation
input only; and T100 was an analysis batch, so no Aleph redundancy has been removed yet.
