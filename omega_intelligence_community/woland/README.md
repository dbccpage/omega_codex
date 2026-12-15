# Woland Intelligence & Execution Estate (`intelligence_community/woland/`)

**AuthorityEffect:** None.

Authoritative storage root for all `/woland` and `/woland-digests` execution runs, digestion artifacts, novellas, teamwork packets, and receipts.

## Directive

Every `/woland` and `/woland-digests` run will write their output directly here and nowhere else:

- **`/woland` Runs:** All execution runs, run packages (`novella.md`, `summary.json`, `receipt.json`, `dda_actions.jsonl`, `ddc.jsonl`), working states, and session receipts are emitted directly under `intelligence_community/woland/` (e.g. `intelligence_community/woland/runs/<task_key>/` or `intelligence_community/woland/`).
- **`/woland-digests` Runs:** All digestion outputs, analysis reports, extracted lesson proposals, temporary backend exchange states, intake packets, and receipts are emitted directly under `intelligence_community/woland/`.
- **Exclusive Output Estate:** Neither `/woland` nor `/woland-digests` may write execution or digestion outputs to other agency trees (`intelligence_community/darpa/`, `intelligence_community/nara/`, etc.), active governance roots, or scratch directories outside `intelligence_community/woland/`.
