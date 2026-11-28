# Codex handoff: Codex Studio slices 1 and 2

**Date:** 28 November 2026.
**Status:** Implementation PR for review. **AuthorityEffect:** None.
**Branch:** `feat/codex-studio-slice2-corpus-ingest`.

Codex: please run an adversarial review followed by a constructive review
of this PR, using the disposition rules in
[Plan 04](../dag_v2/plan_04_codex_adversarial_review_workflow.md). Merge is
not authorized by this document. The author decides on merge after review.

## Start here

1. Read [AGENTS.md](../../AGENTS.md) and [CONTRIBUTING.md](../../CONTRIBUTING.md).
2. Read [apps/codex_studio/README.md](../../apps/codex_studio/README.md).
3. Record the PR head SHA you review. Review committed bytes only.
4. The branch contains two feature commits plus one merge of `origin/main`:
   - `b74126bf1` Slice 1: schema core, domain layer, tests.
   - `aa7f7888a` Slice 2: corpus ingest, migration `0002`, tests.
   - Merge of `origin/main` at `a6a64bc71`, then a repair commit that also adds
     this file.

## What the PR changes

All code is new and lives under `apps/codex_studio/`. This file is the
only change outside it. No existing file in `apps/codex_reader`,
`apps/codex_search`, `apps/codex_papers`, `apps/codex_omega_one`, `dag/`
or `atlas/` is modified.

| Layer | Path | Contents |
| --- | --- | --- |
| Domain | `backend/domain/rop/result.py` | `Result`, `Ok`, `Err`, `Refusal`, `StudioErrorCode`, `sequence`, `traverse` |
| Domain | `backend/domain/models/relvars.py`, `corpus.py` | Closed enums (`StageKey`, `ReadinessColor`, `BucketCode`, `EdgeKind`, `SourceBucket`, `StatusDetail`) and frozen DTOs with `type(x) is int` guards |
| Domain | `backend/domain/services/closure_hasher.py` | `compute_transitive_closures`: topological SHA-256 closure digests; refuses cycles and missing parents |
| Domain | `backend/domain/services/corpus_mapper.py` | `build_corpus_snapshot`: validates `dag/derivation_dag.json` and maps it to relvar tuples |
| Domain | `backend/domain/ports/` | Protocols for schema audit, reads, corpus source and ingest |
| Application | `backend/application/` | `VerifySchemaInvariantsUseCase`, `IngestCorpusSnapshotUseCase` |
| Infrastructure | `backend/infrastructure/persistence/alembic/versions/0001_*.py` | Schema `codex_studio`: catalogs, temporal relvars, partitioned `receipt`, five views, `kwik_kwio_as_of` |
| Infrastructure | `backend/infrastructure/persistence/alembic/versions/0002_*.py` | Corpus catalogs, six more temporal relvars, `v_corpus_parity_summary` |
| Infrastructure | `backend/infrastructure/persistence/ingest_repository.py` | `COPY` into temp tables, then set-based close and insert per relvar |
| Infrastructure | `backend/infrastructure/filesystem/corpus_reader.py` | Reads the DAG JSON and hashes each top-level `atlas/` file |
| Entrypoint | `backend/entrypoints/ingest_cli.py` | CLI wrapper; not exercised by tests |

Schema rules the tests check against the catalog: no nullable columns in
base tables, no `ARRAY` columns, no triggers. Temporal relvars use
`valid_during TSTZRANGE` with an `EXCLUDE USING gist` constraint per key.

## How to reproduce

Requirements: Python 3.12 with `sqlalchemy`, `alembic`, `psycopg`, `pytest`,
`ruff`; PostgreSQL 19 binaries with the `btree_gist` and `vector` extensions.
The fixture runs `initdb` and `pg_ctl` on a free `127.0.0.1` port under the
pytest base temp directory. It does not touch the installed PostgreSQL
service. Override the binary directory with `CODEX_STUDIO_PG_BIN`.

```powershell
$env:PYTHONPATH = "$PWD"
py -3.12 -m ruff check apps/codex_studio
py -3.12 -m pytest --basetemp=.tmp_verify apps/codex_studio/backend/tests -q -p no:cacheprovider
```

Observed on Windows, at the merged tree before the final commit:
`ruff` reported `All checks passed!`; pytest reported `13 passed in 29.94s`
with no failures or skips. The repository pre-commit module
`omega_engine_operations.use_cases.cicd.republication_checklist_gate` named
in the GitHub skill is not present in this checkout, so it was not run.

## What the tests cover

- Architecture: AST import checks keep `domain/` free of IO, ORM and outer
  layers, and keep `application/` free of infrastructure. One synthetic leak
  checks that the detector fails.
- Unit: ROP combinators; strict integer guards; closure digests change
  downstream when a parent changes; cycle and missing-parent refusals;
  mapper refusals for a dangling edge, unknown term, unknown status and a
  cycle; mapper output matches the live JSON node, edge and term sets, and
  the snapshot digest is stable across two runs.
- Integration (Slice 1 database): catalog invariants; overlap, `NULL` and
  self-loop insert rejections; triggerless green-to-yellow staleness after
  an upstream artifact change; receipt partition routing; FTS and pgvector
  queries; `kwik_kwio_as_of` recovering the earlier state.
- Integration (separate `codex_studio_corpus` database): ingest of the live
  DAG and atlas; parity counts equal to counts computed from the JSON; a
  repeat ingest returning the existing revision with zero rows changed; a
  one-node statement change adding exactly one `node_statement` interval and
  more than one closed `artifact` interval; `kwik_kwio_as_of` returning the
  pre-change statement.

## Repair review

The [original repair handoff](CODEX_REPAIR_HANDOFF.md) records the findings
against the reviewed head. The repair candidate follows the
[Plan 04](../dag_v2/plan_04_codex_adversarial_review_workflow.md) dispositions
below. The source for this slice is the tracked monolithic DAG and the
immediate Atlas files. PostgreSQL is a rebuildable view of those inputs.

| Finding | Disposition and regression |
| --- | --- |
| P1-1 historical reuse | ACCEPT_AND_FIX. Tip equality alone permits reuse. The tests replay A, publish B, restore A and verify the revision chain and effective projection. |
| P1-2 artifact object | ACCEPT_AND_FIX. Hash the canonical object and project nested and legacy locators. The DER-05 control checks Lean locators and the exact affected closure set after a document reference edit. |
| P1-3 partial digest | ACCEPT_AND_FIX. Serialize all normalized snapshot fields with a version tag. Tests mutate a source layer and the TFQ-0537 Lean module. |
| P1-4 concurrency | ACCEPT_AND_FIX. Take the advisory transaction lock before reading the tip. A lock holder witnesses both contenders waiting, then the test compares the chain and live node IDs. |
| P2-5 malformed Terms | ACCEPT_AND_FIX. Validate field types before normalization. Null defines_terms is the export's compatible empty value. |
| P2-6 mismatched owner | ACCEPT_AND_FIX. Both reads use one time-scoped lookup keyed by artifact and node. A receipt from the wrong owner and a future receipt exercise the boundary. |
| P2-7 COPY escape | ACCEPT_AND_FIX. Catch psycopg errors after transaction rollback. The NUL control checks there is no revision or node presence after the refusal and a retry succeeds. |
| Identifier regex and UTF-8 | ACCEPT_AND_FIX. Test terminal newlines through both public entry points and test an invalid UTF-8 file. |
| ORM generated columns | ACCEPT_AND_FIX. A real flush inserts stage and statement rows and reads the server-generated values. |
| Migration whitelist and downgrade | ACCEPT_AND_FIX. Restore the original edge kinds on empty downgrade, then upgrade and check the description constraint. Existing edges of the additional kinds block downgrade. |
| Term-definition receipt identity | ACCEPT_AND_FIX. A node's artifact digest includes its normalized `defines_terms` list and the `(term_id, defining_dag_id)` bindings for terms it declares, holds, or is recorded as defining. Explicit derives, supplies_terms, and proves edges still propagate those hashes. Catalog membership does not add a dependency edge. |
| Full downgrade to base | ACCEPT_AND_FIX. The `0001` downgrade drops application objects and leaves `codex_studio.alembic_version` until Alembic deletes the revision row. The regression runs `head → base → head`. |
| Offline upgrade SQL | ACCEPT_AND_FIX. Offline mode emits `CREATE SCHEMA IF NOT EXISTS codex_studio` before migrations. The regression generates the script and executes it on an empty database. |
| Node retirement and term ownership | ACCEPT_AND_FIX. Temporal presence drives live and historical node reads. Test that removed nodes disappear and definition ownership returns on restore. |
| Ambiguous proof anchor hash | ACCEPT_AND_FIX. The persisted field is locator_sha256, as exercised by PostgreSQL and mapper tests. |
| Statement edit closure coverage | ACCEPT_AND_FIX. Compute the expected descendants independently and compare exact closed statement and artifact sets. |
| Stage mapping | UNRESOLVED_DECISION. The source layer is preserved and the projected mapping is provisional. Approval requires reviewing the map against the planned stages. |
| A1 wording | ACCEPT_AND_FIX. The stable code displays as “Base”. |
| Receipt partitions | DEFER_WITH_SCOPE. A default partition accepts out-of-window dates. Partition maintenance belongs to a persistent-store slice. |

Local repair verification used Python 3.12, PostgreSQL 19 with pgvector,
and Ruff 0.17.6. The Studio suite passed 41 tests. The three CircleCI jobs
on the prior PR head and on current main show no job start and report
“Task information unavailable”. Vercel records a deployment quota failure.

The follow-up for term-definition receipts, downgrade to base, and offline
SQL was checked on Python 3.12 with the suite’s PostgreSQL 19 fixture.
Ruff passed and the Studio suite passed 46 tests.

The imported readiness color comes from the source status. The effective
projection can downgrade a green node with a missing, failed or stale
receipt. Ingest registers locators and does not execute proof/check code
or insert verification receipts. Only derives, supplies_terms and proves
affect closure propagation. Atlas metadata identifies on-disk bytes.
Semantic correspondence, full graph v2 publication and approval of the
stage mapping remain separate work. Under direct database edits, matching
the tip digest cannot detect projection drift.

## Next slice (not in this PR)

Slice 3 would add read endpoints and hybrid FTS plus vector search over the
views. It depends on the review outcome for limitations 1 to 3.
