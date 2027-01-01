# Omega Engine Government Councils (`omega_engine_governance`)

**AuthorityEffect:** `None`

Contracts here are declared documents. The corpus walk reports a status, and no operational validator is wired.

## Core System Architecture

1. **`_law/`**: Declared constitutional rules, mathematical invariants, and verification gate documents.
   - `00_constitution/` — Axiomatic legal gates, authority ceilings, LLM boundary laws.
   - `10_math/` — Categorical algebra, analysis, geometry, quantum foundation contracts.
   - `20_execution/` — Solvers, engines, pipelines, sandbox bounds, ROP runtimes.
   - `30_evidence/` — Certifiers, receipts, state envelopes, immune system ledgers.
   - `40_packets/` — Wires, packetization, replay traces, typed token exchange.
   - `50_os/` — CAS stores, memory caches, IPC channels, process lifecycle contracts.
2. **`anomalon_councils/`**: Sovereign Anomalon Councils estate, canonical rules, cognitive warfare defense registries, and Woland retinue deliberation.
3. **`domain/` & `use_cases/`**: Domain protocol models, Blackrod enforcement interceptors, and Woland stress-testing runners.

## Directory Structure

```text
omega_engine_governance/
├── __init__.py
├── README.md
├── _law/                               # The 6-strata Central ASI Contract & Legal Governance Estate
│   ├── 00_constitution/
│   ├── 10_math/
│   ├── 20_execution/
│   ├── 30_evidence/
│   ├── 40_packets/
│   └── 50_os/
├── contracts/
│   └── contract_canonical_definitions/ # YAML projections read by cargo build.rs
├── anomalon_councils/                  # Sovereign Anomalon Councils, CW defenses, Woland retinue
├── domain/                             # Core governance domain protocols & interceptors
├── infrastructure/                     # Persistence & boundary adapters
├── use_cases/                          # Woland scene runner & deliberation workflows
└── tests/                              # Verification test suites
```

## Invariants

1. **Sovereign Estate Boundary:** All council specifications, retinue definitions, cognitive warfare defense registries, and deliberation use cases reside strictly in `omega_engine_governance`.
2. **Authority Separation:** Deliberation, critique, and red-teaming operate under `AuthorityEffect: None`. Machine execution authorization is strictly orthogonal.

The first OEGOV003 runtime slice provides [configured standard proposal decisions](documentation/oegov003_standard_decisions.md)
through the existing deliberation workflow. It requires authenticated, scoped ballots
and derives exact weighted outcomes. The next slice adds an [authenticated decision API
and recorded-decision viewer](documentation/oegov003_decision_http.md) for host-provisioned
sessions. [Configured meeting creation](documentation/oegov003_configured_start.md)
adds public creation from host-owned profiles and persists the exact motion text.
The broader meeting runtime remains in progress.

[Proposal verification](documentation/oegov003_proposal_verification.md) rechecks
finalized decisions against a consumer's expected context and current seat grants.
Legacy tally calculations are explicitly advisory and cannot verify a decision.

[Keyed finalization retries](documentation/oegov003_finalization_retries.md) recover
recorded resolutions and vetoes after restart without repeating the audit or write.

[Observation continuity](documentation/oegov003_observation_continuity.md) preserves the
four existing observation lists in SQLite and exposes authenticated recording and
display. These are recorded attributions with unverified participation, outside the
decision receipt's coverage.

[Observation request IDs](documentation/oegov003_observation_retries.md) allow safe
retries across reloads and terminal closure, while refusing conflicting reuse.
