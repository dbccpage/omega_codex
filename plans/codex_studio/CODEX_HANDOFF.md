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

## Known limitations for the adversarial pass

These are present on purpose or not yet addressed. Please confirm, dispute
or extend them.

1. **Stage and readiness mapping is unreviewed.** `_LAYER_TO_STAGE` and
   `_STATUS_TO_READINESS_AND_BUCKET` in `corpus_mapper.py` were chosen by the
   implementing agent. The author has not approved them. For example,
   `6_WDP_CANONICAL_CHAPTER` maps to `s09_finite_physics_quantum`.
2. **Readiness colours come from labels, not receipts.** A node marked
   `LEAN4_VERIFIED` is green on ingest. No Lean or Cargo receipt is recorded.
3. **Closure digests cover the DAG JSON, not the sources.** A node's content
   hash covers its title, statement, status and artifact path strings. A
   change to a Lean or Rust file does not change any digest.
4. **`proof_anchor.source_sha256` is not a file digest.** It is a SHA-256 of
   `[anchor_kind, target_ref]`.
5. **Term statements are placeholders.** `term.statement` is generated text
   naming the defining node. `term` uses `ON CONFLICT DO NOTHING`, so a later
   change is ignored.
6. **Nodes are never retired.** `dag_node` has no validity interval. A node
   removed from the JSON keeps its row. `v_corpus_parity_summary.node_count`
   counts every node ever ingested.
7. **Closure parents use only `derives`, `supplies_terms` and `proves` edges.**
   `extends_to` and `motivates_bridge` do not affect staleness.
8. **Atlas files are registered, not stored.** `atlas_document` records path,
   media kind, size and SHA-256. The bytes stay in `atlas/`.
9. **No concurrency control.** Two simultaneous ingests are not serialized by
   an advisory lock. A non-increasing `recorded_at` is refused.
10. **Idempotency trusts the snapshot digest.** A matching `rev_sha256`
    returns early even if table rows were edited by hand.
11. **Dynamic SQL.** `ingest_repository.py` builds statements with f-strings
    from internal constants. No caller input reaches those names.
12. **Migration `0002` downgrade is not exact and is untested.** It does not
    restore the original `edge_kind_catalog` check or remove the inserted
    rows.
13. **Fixed receipt partitions.** `0001` creates monthly partitions for
    October 2026 to January 2027 plus a default partition.
14. **Wording.** `bucket_catalog` row `A1` reads `Axiom / Base Principle`.
    That may conflict with the Terms wording rule in AGENTS.md. The mapper
    does not assign `A1`.
15. **Weak bounds in one test.** The mutation test checks
    `rows_closed >= 2` and closed artifacts `> 1`, not the exact affected
    set.

The zero-`NULL`, no-array and no-trigger checks are schema-style checks.
They are not evidence of graph soundness, correct Terms supply or recovery
behavior (Plan 04, section 4).

## Suggested review focus

- SCD close and insert logic in `_sync_temporal_relvar` and the all-key
  branch: interval boundaries, re-adding a removed key, and changes inside
  a single transaction.
- Whether `v_kwik_node_knowledge` and `kwik_kwio_as_of` agree for the same
  instant.
- Refusal paths that return inside `engine.begin()`: confirm none commits a
  partial revision.
- Mapper validation gaps against the live JSON shape, such as non-string
  artifacts or `null` fields.
- Clean Architecture boundaries against the repository rules.

## Response protocol

Report each finding with the claim or invariant, the exact file and head,
the trigger, the observed behavior and a minimal reproducer. The author's
swarm will respond with `ACCEPT_AND_FIX`, `DISPUTE_WITH_EVIDENCE`,
`DEFER_WITH_SCOPE` or `UNRESOLVED_DECISION`. Fixes will be batched and the
changed head re-reviewed. The default budget is one review, one repair
round and one decision checkpoint.

## Next slice (not in this PR)

Slice 3 would add read endpoints and hybrid FTS plus vector search over the
views. It depends on the review outcome for limitations 1 to 3.
