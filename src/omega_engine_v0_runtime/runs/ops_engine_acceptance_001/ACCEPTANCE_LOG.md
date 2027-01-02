# Omega Engine operational acceptance — run 001 (2027-01-01)

Entry point: `omega-v0 ops` (existing `src/omega_engine_v0_runtime` binary), demands in `demands.txt`, receipts in `receipts.jsonl` in this directory.

Command (repo root, Rust 1.90.0, debug build):

```
cargo +1.90.0 build --offline -p omega_engine_v0_runtime --bin omega-v0   # in src/
cargo +1.90.0 build --bin aleph-ir                                        # in src/alephir/ (one online fetch: zstd)
src/target/debug/omega-v0 ops --demands src/omega_engine_v0_runtime/runs/ops_engine_acceptance_001/demands.txt --store src/omega_engine_v0_runtime/runs/ops_engine_acceptance_001 --bridge src/omega_engine_v0_runtime/ops_bridge.py --aleph-ir-bin src/alephir/target/debug/aleph-ir
```

Totals: 12 demands, wall time ~1.0 s, **LLM calls 0, tokens 0, cost $0** across the whole run. Every receipt is digest-bound (SHA-256) and re-verified on retrieval; hashes are indexes, not proof — reuse re-runs the underlying checker.

| Test | Disposition | Elapsed (ms) | Verification (actual) |
|---|---|---:|---|
| OE-001 | VERIFIED | 148 | rational_identity checker verdict Pass: polynomial normal forms equal over Q^n (exact) |
| OE-002 | VERIFIED | 72 | rational_identity checker verdict Pass: polynomial normal forms equal over Q^n (exact) |
| OE-003 | VERIFIED | 164 | independent verifier verify_coordinate_certificate rechecked feasibility and the matching dual bound (norm == bound == phi): True |
| OE-004 | REPAIRED_VERIFIED | 63 | signed_graph checker verdict Pass on the repair certificate against the original graph; fresh identify() on repaired graph: protected sign preserved a |
| OE-005 | LIFTED_VERIFIED | 63 | fresh identify() on lifted graph: protected sign preserved = true, phi not increased = true |
| OE-006 | REJECTED | 67 | rational_identity checker verdict Fail; counterexample at x=2: instance evaluates false |
| OE-007 | VERIFIED | 58 | independent union-find recomputation agrees with left_kan classes; validation ops counted 0 |
| OE-008 | VERIFIED | 64 | identify() recomputed in this run; the syndrome above is the recomputed defect |
| OE-009 | RESIDUAL_UNRESOLVED | 64 | none run: no checker applies to an unowned demand kind |
| OE-010 | REUSED_VERIFIED | 77 | independent verifier verify_coordinate_certificate rechecked feasibility and the matching dual bound (norm == bound == phi): True |
| OE-011 | TAMPER_REJECTED | 0 | digest recompute mismatch: stored 90d37ae2b30e5f720a3db61acfdbab9fbfa92704303ce548ff0edfa5e0156499 != recomputed 08512701a1ad2d8b182ac13211d0c977cce29 |
| OE-012 | STALLED_BUDGET | 149 | signed_graph checker verdict no certificate produced on the repair certificate against the original graph; fresh identify() on repaired graph: protect |

## Per-test record

### OE-001 — identity — VERIFIED
- Demand: `OE-001 | identity | stmt=(x+1)**2 == x**2 + 2*x + 1`
- Retrieved: alephir: ingest ok; query --contains "seed_binomial_square" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[{"id":1,"module":"OpsEngine","name":"OpsEngine.seed_binomial_square","kind":"theorem","owner":"","universe_count":0,"exact_key":"d6f92999acba189a36d2978549fbcc59e555f787eb5f5d5c8c2067aaf02ff520","type_key":"7b7d663183e649bb436b91d2262900c04f
- Operads executed: RationalIdentityChecker (domain::verification)
- Antibodies: (none)
- Obstruction: 
- Repair / lift: 
- Verification: rational_identity checker verdict Pass: polynomial normal forms equal over Q^n (exact)
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 148 ms
- Obligations: (none)
- Receipt digest: `1d49eda6b7e00eb6ccf1ab2341b42f183a7cfe35c81bc3bed51336238b8f57bb`

### OE-002 — identity — VERIFIED
- Demand: `OE-002 | identity | stmt=(x+1)**2 == 1 + 2*x + x**2`
- Retrieved: alephir: ingest ok; query --contains "OE-002" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}; structural match (normal-form equivalence of both sides): seed_binomial_square
- Operads executed: structural retrieval via RationalIdentityChecker side-equality; RationalIdentityChecker (domain::verification)
- Antibodies: (none)
- Obstruction: 
- Repair / lift: 
- Verification: rational_identity checker verdict Pass: polynomial normal forms equal over Q^n (exact)
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 72 ms
- Obligations: (none)
- Receipt digest: `7dd7adfa9d3d2df7af7a1103e80947a337a1cf17a3f7c12eb0dc305b2381f1b5`

### OE-003 — coda_packet — VERIFIED
- Demand: `OE-003 | coda_packet | payload={"values":[2,-3,5]}`
- Retrieved: alephir: ingest ok; query --contains "OE-003" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: bridge:coda_packet (canonical atlas implementation); CODA coordinate_packet + verify_coordinate_certificate (ANA-013)
- Antibodies: (none)
- Obstruction: CODA packet grade NonclosedDefect: phi=8, gamma=5; dual=('0', '-1', '1') certifies the exact residual bound
- Repair / lift: repair coordinate t=-2; residual=('0', '-3', '5')
- Verification: independent verifier verify_coordinate_certificate rechecked feasibility and the matching dual bound (norm == bound == phi): True
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 164 ms
- Obligations: (none)
- Receipt digest: `90d37ae2b30e5f720a3db61acfdbab9fbfa92704303ce548ff0edfa5e0156499`

### OE-004 — signed_repair — REPAIRED_VERIFIED
- Demand: `OE-004 | signed_repair | graph=5;0,1,0;0,2,1;1,2,0;0,3,0;0,4,0;3,4,0 | protected=0,3,4`
- Retrieved: alephir: ingest ok; query --contains "OE-004" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: signed graph: phi=1+1, syndrome class h1=2;class=10, h1=2
- Repair / lift: stacked_cycle_repair attempt 1: phi 1+1 -> 0+1
- Verification: signed_graph checker verdict Pass on the repair certificate against the original graph; fresh identify() on repaired graph: protected sign preserved and floor 0 = true
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 63 ms
- Obligations: (none)
- Receipt digest: `490af7bc9c8fb45ccab8feeff1631d489ea8ec605da1ad97c9b8ea8011cbef82`

### OE-005 — signed_lift — LIFTED_VERIFIED
- Demand: `OE-005 | signed_lift | graph=5;0,1,0;0,2,1;1,2,0;0,3,0;0,4,0;3,4,0 | protected=0,3,4 | edge=0`
- Retrieved: alephir: ingest ok; query --contains "OE-005" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: signed graph: phi=1+1, syndrome class h1=2;class=10, h1=2
- Repair / lift: admit_lambda edge 0: phi 1+1 -> 0+1; protected sign 0 -> 0
- Verification: fresh identify() on lifted graph: protected sign preserved = true, phi not increased = true
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 63 ms
- Obligations: (none)
- Receipt digest: `de3dd0ec3345e1885964b68aef967cdb6f84fa6a09e5c089bbb7fa77c678a125`

### OE-006 — identity — REJECTED
- Demand: `OE-006 | identity | stmt=(x+1)**2 == x**2 + 1`
- Retrieved: alephir: ingest ok; query --contains "OE-006" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: RationalIdentityChecker (domain::verification)
- Antibodies: false-assertion rejection (exact counterexample)
- Obstruction: identity refuted by exact normal-form comparison
- Repair / lift: 
- Verification: rational_identity checker verdict Fail; counterexample at x=2: instance evaluates false
- Woland gate: DiagnosticOnly (harness_fail); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 67 ms
- Obligations: (none)
- Receipt digest: `e3fcc9c217071a4a45eabc3448e12a8b271b5b0929d3b2c521ce7c2bafb1bf3f`

### OE-007 — quotient_kan — VERIFIED
- Demand: `OE-007 | quotient_kan`
- Retrieved: alephir: ingest ok; query --contains "OE-007" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: kan::left_kan (coend quotient)
- Antibodies: (none)
- Obstruction: 
- Repair / lift: quotient classes: [[0, 2], [1, 3], [4]]
- Verification: independent union-find recomputation agrees with left_kan classes; validation ops counted 0
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 58 ms
- Obligations: (none)
- Receipt digest: `258e0c0a4c000a896fad2fb9d5d676baf64995570517b07035f6274079c38464`

### OE-008 — signed_report — VERIFIED
- Demand: `OE-008 | signed_report | graph=5;0,1,0;0,2,1;1,2,0;0,3,0;0,4,0;3,4,0 | protected=0,3,4`
- Retrieved: alephir: ingest ok; query --contains "OE-008" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: signed graph: phi=1+1, syndrome class h1=2;class=10, h1=2; LOCAL-TO-GLOBAL DEFECT: local cycle signs [0, 1] do not descend to a global section (nonzero syndrome)
- Repair / lift: local cycle signs [0, 1]; global sign class zero = false
- Verification: identify() recomputed in this run; the syndrome above is the recomputed defect
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 64 ms
- Obligations: (none)
- Receipt digest: `d3bde6c6a1044d1cdcb241802f2d2fa9a16b820271a4df5df68caf55bd8f966b`

### OE-009 — classify_morse_theory — RESIDUAL_UNRESOLVED
- Demand: `OE-009 | classify_morse_theory | text=classify all closed simply connected 4-manifolds up to homeomorphism`
- Retrieved: alephir: ingest ok; query --contains "OE-009" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: no retrieval hit and no executable owner for this demand kind
- Repair / lift: 
- Verification: none run: no checker applies to an unowned demand kind
- Woland gate: ObligationOpen (unresolved_obligation); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 64 ms
- Obligations: bounded assistance request: one bounded LLM proposal for demand kind 'classify_morse_theory' with max_calls=1, max_tokens=2000; proposal would return as an unverified candidate requiring host-checker verification before any verified status
- Receipt digest: `a7c6fb99e887c2052947fcdd763d05f3488f3bcb473bf78e47df303c84700444`

### OE-010 — coda_packet — REUSED_VERIFIED
- Demand: `OE-010 | coda_packet | payload={"values":[2,-3,5]}`
- Retrieved: receipt-store hit: OE-003 (VERIFIED)
- Operads executed: bridge:coda_packet (canonical atlas implementation); CODA coordinate_packet + verify_coordinate_certificate (ANA-013)
- Antibodies: (none)
- Obstruction: CODA packet grade NonclosedDefect: phi=8, gamma=5; dual=('0', '-1', '1') certifies the exact residual bound
- Repair / lift: repair coordinate t=-2; residual=('0', '-3', '5')
- Verification: independent verifier verify_coordinate_certificate rechecked feasibility and the matching dual bound (norm == bound == phi): True
- Woland gate: Verified (host_pass_no_effective_reject); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 77 ms
- Obligations: (none)
- Receipt digest: `e0f246932052b1de5bf14c052cbf693f1b7fefc3152544bddce0383907a66408`

### OE-011 — tamper_check — TAMPER_REJECTED
- Demand: `OE-011 | tamper_check | receipt_id=OE-003 | field=verification | value=forged-pass`
- Retrieved: (none)
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: receipt OE-003 field verification altered
- Repair / lift: 
- Verification: digest recompute mismatch: stored 90d37ae2b30e5f720a3db61acfdbab9fbfa92704303ce548ff0edfa5e0156499 != recomputed 08512701a1ad2d8b182ac13211d0c977cce296467972b4eaf9a2472251086f43; receipt rejected
- Woland gate: DiagnosticOnly (harness_fail); CanContinue: not consulted
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 0 ms
- Obligations: (none)
- Receipt digest: `a6ee7bfc911f257e206ceb87bacb0a2c0ad54653b8e1c0346bad15ed6db53fe6`

### OE-012 — signed_repair — STALLED_BUDGET
- Demand: `OE-012 | signed_repair | graph=4;0,1,0;0,2,1;0,3,0;1,2,0;1,3,0;2,3,0 | protected=0,2,3 | attempts=8 | budget=3`
- Retrieved: alephir: ingest ok; query --contains "OE-012" -> {"schema":"aleph_ir.engine_result/v1","authority_effect":"None","outcome":"accepted","payload":[]}
- Operads executed: (none)
- Antibodies: (none)
- Obstruction: signed graph: phi=1+1, syndrome class h1=3;class=100, h1=3
- Repair / lift: stacked_cycle_repair attempt 2 refused: Infeasible; heal_once refused: ErasedDistinction; continuation budget exhausted at attempt 3 of 8 requested
- Verification: signed_graph checker verdict no certificate produced on the repair certificate against the original graph; fresh identify() on repaired graph: protected sign preserved and floor 0 = false
- Woland gate: ObligationOpen (unresolved_obligation); CanContinue: Prime 002 CanContinue: {"verified": true, "operad": "Prime 002 CanContinue (ANA-009)", "obstruction": "continuation predicate evaluated on the nine canonical conjuncts", "action": "CanContinue = False
- LLM calls 0, tokens 0, cost (microUSD) 0, elapsed 149 ms
- Obligations: (none)
- Receipt digest: `0caa0f09be9724d390123a4d4cc1de76cd584ca0b3abfe1af9dc95ef670af67b`

## Decisive comparison (OE-003 -> OE-010)

OE-003 first execution: 164 ms (bridge execution + independent CODA verification + AlephIR ingest/query). OE-010, the identical demand under a new id: 77 ms — receipt-store hit, result re-verified by the same independent verifier before reuse, no model call either time ($0). The saving is the retrieval short-circuit (no AlephIR ingest/query cycle, no re-derivation); verification is NOT skipped on reuse.

## What remains RED / not claimed

- AlephIR retrieval coverage is the engine's own corpus (seed knowledge base + prior receipts) ingested into an AlephIR SQLite DB per run — not the full Lean declaration corpus. Wiring `aleph-ir ingest` over the fm/lean ExportIR corpus is the named next step.

- OE-009's residual is isolated with a bounded-assistance request recorded; no model was called and nothing was spent. The request is a receipt field, not an executed call.

- OE-005's lift is `signed::admit_lambda` (the existing Lambda admission in the signed-graph fixture), not a general structural-lift engine.

- The DDC package (`atlas/ANA-008-DDC/code/ddc/__init__.py`) cannot be imported as a package at this pin (it imports `BinaryLinearMap` from `ddc.cochain`, which no longer defines it); the bridge loads the leaf modules under a stub package namespace. The descent/tape modules themselves execute and verify. Package repair is the DDC owner's slice, not done here.

- Historical Python repair machinery (`paper_repair_tent_v1.py` etc. in `omega_engine/omega_engine_research_papers`) was inspected but not wired: its domain is paper-iteration repair, and no acceptance demand tonight maps to it without forcing. The tent pattern (producer/verifier separation) is the pattern the bridge follows with CODA/Prime verifiers.
