# Codex handoff: PR #664 repair round 1

**Date:** 28 November 2026.
**Status:** Repair round not started. **AuthorityEffect:** None.
**PR:** [#664](https://github.com/dbccpage/omega_codex/pull/664), branch
`feat/codex-studio-slice2-corpus-ingest`.
**Reviewed head:** `18ebb90164d1d36d39e0597a6c7b5135a59a9ca6`.
**Base:** `a6a64bc71adb5b74dc6511b4c9bb77020e42383f`.

Codex: you now own this repair round. The Gemini session ended because its
token budget ran out. No code has changed since the reviewed head; this
file is the only addition. Keep #664 unmerged. Merge needs explicit author
instruction after a review of the repaired head.

Read first: [AGENTS.md](../../AGENTS.md), the earlier
[handoff](CODEX_HANDOFF.md), your review comment on #664 (request changes,
four P1, three P2 findings), and
[Plan 04](../dag_v2/plan_04_codex_adversarial_review_workflow.md).

## Facts gathered after your review (not yet acted on)

### Live artifact object schema (`dag/derivation_dag.json` at the head)

- `artifacts` is a dict on all 4,802 nodes.
- Keys and value types:

| Key | Nodes | Types |
| --- | --- | --- |
| `doc_refs` | 4,802 | list of str |
| `rust_checks` | 4,743 | list of str |
| `lean_file`, `lean_module`, `receipt_json` | 4,641 | str (1,985) or null (2,656) |
| `lean_theorems` | 4,641 | list of str |
| `rust_modules` | 462 | list of str |
| `rust_correspondence` | 193 | str |
| `legacy_audit_scripts` | 32 | list of str |
| `rust_receipt_json` | 18 | str |
| `lean_files` | 4 | list of str |
| `rust_diagnostics`, `rust_adapters`, `agda_files` | 1 each | list of str |
| `receipt_checker_after_registration` | 1 | str |

- Legacy top-level fields: `lean_module` is a str on 173 nodes,
  `rust_module` on 157, and `lean_theorems` a list on 173. `DER-05` has
  none of these at top level; its Lean module data is only in `artifacts`.
- No string in any node contains a NUL byte.

### Other field types

- `id`, `code`, `title`, `statement`, `layer`, `bucket`, `status_detail`
  are str on every node. `holds_on` is a list on every node.
- `defines_terms` is a list on 2,331 nodes and **explicit `null`** on
  2,471. It is never absent. A strict "absent only" default would reject
  the live corpus. Decide whether `null` is an accepted empty value for
  this field only.
- All 120 `terms_catalog` values are str and every one names an existing
  node ID.

### CI

| Commit | Lean | Rust | Governance audit | Vercel |
| --- | --- | --- | --- | --- |
| Base `a6a64bc71` | success | success | success | success |
| PR head `18ebb9016` | failure | failure | failure | success |
| Current `origin/main` `a639069d5` | failure | failure | failure | failure |

The PR adds files only under `apps/codex_studio/` and `plans/codex_studio/`.
The failure causes were not established. Job links for the head are on the
[checks page](https://github.com/dbccpage/omega_codex/pull/664/checks).
Merge current `origin/main` and compare before attributing failures to
this PR.

### Ruff

The author ran ruff 0.14.13; your run used 0.17.6 and reported 28 findings.
There is no `pyproject.toml` at the repository root. `uv` and `uvx` are
installed, so `uvx ruff@0.17.6 check apps/codex_studio` can reproduce your
result. Record the pinned version in the README.

## Proposed repair design (not implemented)

Edit migrations `0001` and `0002` in place. They exist only on this
unmerged branch and have never been applied to a persistent database.
Adding a corrective `0003` is the alternative if you prefer an unchanged
reviewed chain.

| Finding | Proposed repair | Regression |
| --- | --- | --- |
| P1-1 historical reuse | Drop `UNIQUE` on `snapshot_rev.rev_sha256` (keep an index). Reuse only when the requested digest equals the tip revision's digest; otherwise insert a new revision and apply the diff. | Fresh DB: A→A no-op; A→B→A restores A with three revisions; remove a node, then restore the original corpus. |
| P1-2 artifact metadata | Validate `artifacts` as a mapping of str, null or list-of-str values. Hash its canonical JSON in the node content hash. Extract anchors from `artifacts.lean_module`, `lean_file`, `rust_modules` and similar fields, keeping top-level `lean_module`/`rust_module` as a stated compatibility rule. | `DER-05` gains its expected anchors; changing `DER-05.artifacts.doc_refs` changes the snapshot digest and the exact closure set. |
| P1-3 incomplete digest | Compute the digest by serializing every field of every record in `CorpusSnapshot` (via `dataclasses.fields`), with a version tag such as `codex_studio.snapshot.v2`. Remove the hand-picked field list. | Changing `source_layer` (`OWE-01`) or top-level `lean_module` (`TFQ-0537`) changes the digest and does not take the reuse path. |
| P1-4 concurrency | `SELECT pg_advisory_xact_lock(<const>)` as the first statement in the ingest transaction, before the digest and tip reads. | A test connection holds the lock; two ingest threads with disjoint one-node snapshots must both wait (`pg_stat_activity` shows lock waits); after release the projection equals the last published snapshot and parent links form a chain. A non-monotonic refusal is acceptable. |
| P2-5 malformed Terms | Check raw types before defaulting. `holds_on` must be a list of str. `defines_terms` may be a list of str or null (pending the decision above). Required text fields must be str without NUL; no `str()` coercion. | `holds_on` set to `None`, `False`, `0`, `""` or `{}` returns a typed refusal. |
| P2-6 receipt ownership | Add `rec.dag_id = a.dag_id` to the live and historical receipt lookups. | A PASS receipt naming another node gives the owner no fresh receipt. |
| P2-7 raw COPY errors | Catch `psycopg.Error` alongside `SQLAlchemyError` outside the transaction context. | Build a snapshot with `dataclasses.replace` so a statement contains `\x00`; assert a typed refusal and zero `snapshot_rev` rows. |
| `fullmatch` | Use `fullmatch` in `DagId` and `Sha256Digest` (constructors and `parse`). | `"N-1\n"` and 64 zeros plus `"\n"` are refused. |
| ORM generated columns | Mark `is_current` and `statement_tsv` as `Computed(..., persisted=True)`. | An ORM insert of a `NodeStageRow` succeeds. |
| `0002` drops unrelated check | Name the whitelist constraint in `0001` and drop only that name in `0002`. | After upgrade, setting `edge_kind_catalog.description = ''` is rejected. |
| Invalid UTF-8 | Catch `UnicodeDecodeError` in `LocalRepoCorpusSource.load_raw_dag`. | A temp DAG file with invalid UTF-8 returns a typed refusal. |
| Limitations 5 and 6 | Add temporal `node_presence` (all-key, per `dag_id`) and `term_definer(term_id, defining_dag_id)` relvars. Parity counts and views use current presence. Set `term.statement` to the term ID as an immutable label and document it. | A removed node drops out of current counts and views; a changed definer creates a new interval. |
| Limitation 4 | Rename `proof_anchor.source_sha256` to `locator_sha256` so it cannot be read as a source-byte digest. | Covered by existing tests after the rename. |
| Limitation 15 | Assert exact sets. For the `OWE-01` statement edit, closed `node_statement` rows are `{OWE-01}`. Closed `artifact` rows are `OWE-01` plus its descendants over `derives`, `supplies_terms` and `proves` edges, computed by BFS in the test. `rows_closed` equals 1 plus that set's size. | Itself. |
| Downgrade | Make `0002` downgrade restore the original whitelist and delete the three added catalog rows, or declare it unsupported. | Fresh DB: downgrade to `0001`, upgrade to head, schema audit passes. |

Test infrastructure suggestion: migrate a template database once in
`conftest.py`, then give each new test a fresh `CREATE DATABASE ... TEMPLATE`
copy. The A→B→A, concurrency, ownership and COPY tests need an empty start.

## Decisions for the author

1. **Meaning of "live".** Option: define the live views as
   `kwik_kwio_as_of(now())` and filter receipts to `verified_at <= now()`,
   so live and historical queries share one definition. The alternative is
   "latest recorded" with future timestamps refused at ingest.
2. **Stage mapping (limitation 1).** Still provisional. Keep
   `node_source_layer` and mark the mapping version as provisional in the
   snapshot contract until approved.
3. **`A1` label (limitation 14).** `Axiom / Base Principle` may conflict
   with the Terms wording rule. Not changed.
4. **`defines_terms: null`.** Accept as empty, or refuse and require the
   exporter to emit `[]`.

## Acceptance before re-review

- All rows above have a passing regression on one committed head.
- `ruff` passes at a pinned version; the full suite passes on PostgreSQL 19.
- CI failures are either resolved or shown to occur on `origin/main`
  without this PR.
- Each finding has an `ACCEPT_AND_FIX`, `DISPUTE_WITH_EVIDENCE`,
  `DEFER_WITH_SCOPE` or `UNRESOLVED_DECISION` record in the PR thread.
- [CODEX_HANDOFF.md](CODEX_HANDOFF.md) is updated so its limitations list
  matches the repaired head.
