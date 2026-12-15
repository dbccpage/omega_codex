# Department of Homeland Security, Office of Intelligence and Analysis (DHS/I&A)

**AuthorityEffect:** None.  
**Agency ID:** `dhs`  
**Designation:** `member` | **Tier:** Tier 3 — Departmental / Service Element / Affiliate | **Clearance:** `internal` | **Status:** `active`

## Mandate

Perimeter defense. Filters ingress at the boundary, screens untrusted input, and maintains the prompt-injection firewall.

## Capabilities

- boundary ingress filtering
- untrusted input screening
- prompt-injection defense
- perimeter policy authoring

## Artifact Contracts

### Authoritative Produces
- `ingress_finding` (subfolder: [`ingress_finding/`](./ingress_finding/))
- `perimeter_filter` (subfolder: [`perimeter_filter/`](./perimeter_filter/))

### Consumes
`sigint_stream`, `threat_fusion`

## Alignment Status

Folder initialized under the v2.0.0 Omega Engine Intelligence Community Canon ([`intelligence_community.yaml`](../../omega_engine_governance/_types/intelligence_community.yaml)). Output alignment to this agency team is in progress.
