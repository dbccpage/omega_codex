# National Counterintelligence and Security Center (NCSC)

**AuthorityEffect:** None.  
**Agency ID:** `ncsc`  
**Designation:** `member` | **Tier:** Tier 2 — National Agency | **Clearance:** `sealed` | **Status:** `active`

## Mandate

Insider risk and exfiltration control. Scores personnel and process exposure, and raises alerts on any artifact leaving its declared boundary.

## Capabilities

- insider threat scoring
- exfiltration detection
- boundary attestation
- credential hygiene review

## Artifact Contracts

### Authoritative Produces
- `insider_risk_score` (subfolder: [`insider_risk_score/`](./insider_risk_score/))
- `exfil_alert` (subfolder: [`exfil_alert/`](./exfil_alert/))

### Consumes
`turn_journal`, `code_audit`, `financial_trace`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
