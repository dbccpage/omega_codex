# Department of the Treasury, Office of Intelligence and Analysis (TREAS/OIA)

**AuthorityEffect:** None.  
**Agency ID:** `treasury`  
**Designation:** `member` | **Tier:** Tier 3 — Departmental / Service Element / Affiliate | **Clearance:** `restricted` | **Status:** `active`

## Mandate

Financial forensics. Follows token flows, reconciles cost ledgers, and flags anomalous spend across agency budgets.

## Capabilities

- financial forensics
- token and cost accounting
- budget anomaly detection
- flow attribution

## Artifact Contracts

### Authoritative Produces
- `financial_trace` (subfolder: [`financial_trace/`](./financial_trace/))
- `cost_ledger` (subfolder: [`cost_ledger/`](./cost_ledger/))

### Consumes
`turn_journal`, `clearing_brief`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
