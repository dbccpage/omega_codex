# Normal forms and 000-ATLAS-DAG: follow-up plan

**AuthorityEffect:** None.

**Status:** Plan only. Phases 1–4 of the normal-forms reconciliation are merged (PRs #1870, #1875, #1879). This plan records what remains. Jeremy decides merges.

**Standing position (Jeremy, 2026-12-30):** No Bible-level reference exists that all paper claims are recorded in the claim ledger, or that the ledger matches the DAG exactly. Until the audit below runs, every atlas claim, ledger row and DAG statement is treated as stale, with AuthorityEffect None. Nothing here authorizes training-data use; that stays NOT AUTHORIZED.

## Open items

| # | Item | Size | Notes |
| --- | --- | --- | --- |
| F1 | 7,439 of 14,406 evidence locators no longer match file bytes (4,640 nodes, 1,201 files) | Large | Left unpinned on purpose. Re-pinning without replay would claim a check that did not run. The Postgres sync refuses until this is resolved. |
| F2 | About 17,600 dead relative links, mostly in the claim ledger | Medium | Fix mechanically only where the moved target resolves unambiguously. Report the rest. |
| F3 | Claims-to-DAG audit: every paper claim checked against its ledger row and DAG node | Large | Replaces the assumption that the ledger is complete. Output is a receipt per claim. |
| F4 | Sync policy for stale locators: replay, or record as STALE | Decision | Needs Jeremy's choice before F1 starts. |
| F5 | CI: Route (changed files) and Development CI reds that predate the Phase 4 work | Small | Route fails on the Aleph census (about 10,584 findings) whenever main moves under fm/lean. Rollup is Development CI. |
| F6 | `m22_gluing_cycle_repair_notes` will not compile: duplicate `ARCHIVE` in `replay_papers_009_011` | Small | Pre-existing; not touched by Phase 4. |
| F7 | Vercel preview rate limit | Small | Platform limit, not a code fault. |

## Order

1. F4: Jeremy decides the sync policy.
2. F5 and F6: small fixes in their own PRs.
3. F2: dead-link repair, one PR, receipt listing each change.
4. F3: claims-to-DAG audit, one PR per paper, each with its receipt.
5. F1: locator replay or STALE recording, following F4.

## Exit condition

A claim leaves stale status only when its ledger row, DAG node and paper text agree in a receipt. Until then it keeps AuthorityEffect None.
