# Rust Governance Records & Tooling Layout

**AuthorityEffect:** None.

All Rust contract, score, and companion documentation records under `code/rust/` are organized here with one Git-tracked folder per Rust source.

## Directory Layout

- `records/<rel_path_under_code_rust>/`
  - `record.contract.score.yaml` — Exact-byte `tfqm.contract-score.v1` contract + score envelope for `code/rust/<rel_path_under_code_rust>`.
  - `record.doc.yaml` — Optional module companion documentation record when present.
- `retired/`
  - `pr516_recovered/` — Exact original bytes of the 353 combined records deleted in PR #516 with surviving or mechanized subjects (1 unmechanized `qm/evidence.rs` record removed).
  - `absent_subjects/` — Surviving records whose bound source paths no longer exist in `code/rust/`.
  - `duplicate_siblings/` — Redundant byte-identical duplicate sibling copies retired during consolidation.
- `history/`
  - `history_ledger.jsonl` — Append-only SHA-256-keyed lineage ledger across TFQM assessments and recovered records.
  - `tfqm_terminal_assessments.json` — Terminal TFQM assessment snapshot resolved by assessment graph lineage.
- `manifests/`
  - `pr516_recovery_manifest.json`, `delta_manifest.{csv,json}`, `full_migration_manifest.json`

## Resolution Precedence & Terms

The Rust `governance` crate (`code/rust/src/governance/`) checks governed sources **on terms** recorded in `governance/policy.json`:

1. Canonical folder record: `governance/rust/records/<rel_path_under_code_rust>/record.contract.score.yaml`
2. Legacy sibling fallback: `<dir>/<stem_or_name>.contract.score.yaml`
3. If **both** files exist simultaneously, verification fails closed with `Rule::Conflict` (`CONFLICT`).

## CLI, Make Contract & Disposable SQLite FTS5 Index

The `.cache/rust_governance_records.sqlite3` SQLite database is disposable and Git-ignored; rebuild it from the tracked files at any time:

```sh
py -3 governance/rust/make_contract.py build-index
py -3 governance/rust/make_contract.py verify-scores
py -3 governance/rust/index_records.py show code/rust/src/governance/src/lib.rs
py -3 governance/rust/index_records.py history code/rust/src/genesis_tm/genesis_tm.rs
py -3 governance/rust/index_records.py search "szollosi" --limit 10
py -3 governance/rust/index_records.py gaps --crate omega_mub --limit 20
```

See `code/rust/Makefile` for standard target names (`check-contracts`, `verify-scores`, `test-oracles`, `delta-manifest`, `build-index`, `clean`).

## Normal forms application review

See [the six-form application policy](records/src/checks/normal_forms/README.md) for current source bindings, known checker gaps, and the consistency check. All six reviewed forms remain blocked for certification.
