# Verifications

Standalone verification artifacts for the Aleph Lean tree: replay/check
Lean files, checker scripts, claim ledgers, and the finite controls that
exercise them. Nothing here is part of the Aleph aggregate build; the
Lean files compile standalone with the Aleph library on `LEAN_PATH`
(Lean 4.35.0, core only), and the Python checkers run by path.

This directory was `fm/lean/verification` (lowercase) until 2026-12-26.
The rename is a pure move: every kept file is byte-identical to its
lowercase predecessor, and every in-repo path reference was updated.
Historical ledgers that record past moves (`aleph_discovery_disposition.tsv`)
still name the old path in their data rows — that is their content, not a
live reference.

## Layout

- Top level: seven standalone Lean checks (passage export, finite-report
  replay, Genesis observation, repair contracts, cosmos experiments,
  task-bound replay, the WDP batch-8 co-import regression), two checker
  scripts (`check_aleph_preservation.py`, `check_lean_statements.py`),
  the Aleph contract/crosswalk TSVs they read, `checkpoint_axioms.txt`
  (bound by name and hash in `fm/code/audit_lean_sources.py`), and the
  replay fixtures the `fm/code` checkers consume.
- `cogops/`, `pfp/`: claim ledgers plus their Python controls.
- `priced_features/`: the priced-feature replay benchmark inputs/outputs.
- `projection_obstruction/`: one canonical `RECEIPT.md`, the claim
  ledger, the machine-parsed `PROMOTION_POLICY.md`, `CONTROL_COUNTS.md`,
  the current axiom audits, three checkers, and the controls.

## Consolidation ledger (2026-12-26)

Before: 87 files, 3,995,288 bytes. After: 71 files (this README
included), ~3.24 MB. Deleted: 18 files, 844,650 bytes of sources,
replaced by one 87,627-byte condensed receipt where applicable.

Deleted, with where the content survives:

- `aleph_relation_contracts.tsv` (601,659 B) — deleted outright. No
  in-repo consumer exists: code search over the whole repository returns
  zero references, and no checker in this directory reads it. It was a
  generated contract snapshot; the surviving contract data is in
  `aleph_babel_contracts.tsv` (kept: `fm/lean/Aleph/README.md` names it
  as the remaining declaration crosswalk).
- `projection_obstruction/`: 13 Markdown receipts/audits
  (`ABSORPTION_AUDIT`, `AXIOM_MANIFEST_REPAIR`, `BUILD_RECEIPT_REPAIR`,
  `CROSSWALK_003_ABSORB`, `CROSSWALK_AUDIT_COMPLETE`,
  `CROSSWALK_RECONCILIATION_REPAIR`, `FINAL_CENSUS_C`,
  `HASH_RECEIPT_REPAIR2`, `README_ABSORB_RESIDUE`, `REPAIR_CENSUS_1531`,
  `SYNTHESIS_REDUNDANCY_AUDIT`, the old `RECEIPT`, and the generated
  `AXIOM_AUDIT_RECEIPT_C`) and 4 text audits
  (`AXIOM_AUDIT_ABSORB_v4.33.0`, `AXIOM_AUDIT_W6_v4.33.0`,
  `AXIOM_AUDIT_C_raw`, `TRACK_D_AXIOM_AUDIT`) — condensed into the new
  `projection_obstruction/RECEIPT.md` (headings, table rows, counts,
  verdicts and fences extracted per source; `TRACK_D_AXIOM_AUDIT.txt`
  reproduced in full as an appendix). Claim-level detail was and is in
  `projection_obstruction/CLAIM_LEDGER.tsv`, unchanged.

Kept despite looking deletable, with the reason:

- `AXIOM_AUDIT_ABSORB_v4.35.0.txt` — current-toolchain audit. (Its
  v4.33.0 twin was byte-identical, md5 `feb531169de3885ce26d0732fcf81a8e`,
  and is the one that was deleted.)
- `AXIOM_AUDIT_C_raw.txt` / `AXIOM_AUDIT_RECEIPT_C.md` are generated
  outputs of `check_axiom_audit.py`; deleting them loses nothing the
  checker cannot regenerate.
- `source_walk_build.log.gz` and `checkpoint_axioms.txt` —
  `fm/code/audit_lean_sources.py` binds both by recorded name and by
  SHA-256 in the scoped-build receipt; they are sole evidence for that
  run, so they stay.
- `aleph_declaration_owners_0a869c16.tsv` — retained byte-for-byte per
  `fm/lean/Aleph/Sciences/ALEPH_OWNERS.md`; the codex-search extractor
  reads it as its owners table.
- `PROMOTION_POLICY.md` — parsed as data by
  `check_crosswalk_reconciliation.py`; not prose, not condensable.
- The seven top-level Lean files — each is invoked by path from a
  `fm/code` checker or its own header (e.g. `check_repair_contracts.py`
  pipes `Verifications/RepairContracts.lean`); folding them into one
  file would break those commands and recreate the illegibility this
  consolidation exists to remove.
