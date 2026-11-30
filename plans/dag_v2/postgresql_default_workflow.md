# Direct PostgreSQL DAG refresh

The default Atlas CLI uses the same local PostgreSQL database as Studio.
Git retains the committed source. PostgreSQL serves versioned claims,
terms, dependencies, source pointers, full-text search and receipt lookups.

The direct refresh reads a fixed Git revision, not working-tree edits.
It uses bounded COPY batches, limits individual source blobs, and creates
no intermediate JSONL files. Complete cards retain terms, grouped
premises, exclusions, source spans and human-review provenance.

Studio's temporal SCD Type 2 projection and omega_memory query data share
one transaction. The query snapshot is initially unpublished. It is
published only after endpoint checks, source hashes, cardinalities and
query-row seals pass. Studio retains its recorded temporal revision
anchor; the reuse seal covers omega_memory rows, not an independent
reconstruction of historical Studio relvars. A later error rolls back both projections.
Additive schema initialization is separate from dataset publication.

A repeated sealed edition is verified and reused without deleting it or
moving the current edition backward. A delayed duplicate that discovers
another publication rolls back its temporary Studio changes. Publication
sequence and publication-time timestamps keep current readers aligned.
Older claim editions and temporal history remain available.

Referenced receipt JSON is stored as original bytea, deduplicated by
SHA-256. A database CHECK verifies the bytes against their content hash.
Snapshot references retain each source path. The import checks byte
bindings and recorded Git inputs; it does not execute proofs or turn
stored source reports into a human approval.

The current input scope includes the complete DAG catalog and canonical
five-field claim sections. It excludes bulk historical prose and paper
intake. Additional source bytes are fetched from the recorded Git revision.
Existing broader prose editions remain separately queryable.

Use the [Atlas commands](../../apps/codex_search/atlas/README.md).
The default connection reads shared Studio settings and permits localhost
only. An explicit SQLite path selects an offline cache. A failed
PostgreSQL connection does not silently create a SQLite database.

Tests use disposable PostgreSQL 19 clusters. They exercise shared commit
and rollback, same-edition reuse, changed-answer rejection, delayed writer
ordering, exact Git sources, dependency semantics and bounded packets.
Validation of an immutable edition intentionally reads every stored row
in that edition using server-side cursors. Ordinary lookup and FTS queries
use their existing primary-key, endpoint and GIN indexes.

Paper ingestion and its vector backfill are independent and remain paused.
This refresh reuses matching DAG vectors when present and generates none.
It does not alter omega_library data or start a worker.
