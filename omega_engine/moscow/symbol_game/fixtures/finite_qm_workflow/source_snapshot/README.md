# Finite-QM catalog source snapshots

AuthorityEffect: None.

The catalog builder retains its two companion inputs here, under the full
companion Git revision: `dag/derivation_dag.json` and
`dag/derivation_dag_operads.binding.yaml`. The bytes must match that commit,
the catalog's SHA-256 pins, and its recorded lengths. Existing snapshots
with different bytes are refused, never overwritten.

These files make the catalog's source references readable in a clean checkout.
They preserve declarations; they do not establish the correctness of the
mathematics or execution of any declared operation. Historical receipts remain
separate from this current catalog.

After committing selected local sources, regenerate with
`python scripts/build_finite_qm_pfp_catalog.py --qm-root <clean-companion-checkout>`.
By default the builder refuses changed selected files in either repository.
To retain an existing historical companion pin while preserving its working
changes, add `--companion-revision <full-commit-id>`. This explicit mode reads
the companion's committed Git blobs, not its working tree or index. The local
selected sources still must match their committed revision. Commit the generated
catalog and the exact companion snapshot files together.
