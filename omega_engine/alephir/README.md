# Aleph IR (`omega_engine/alephir`)

**AuthorityEffect:** None. This package is the Python 4-layer Clean Architecture controller, differential reference oracle, and Lean/Rust orchestration harness for Aleph IR. It does not replace Lean 4 kernel checking or claim mathematical authority beyond emitted receipts.

## Authoritative Monograph & Archived Documentation

Most prose documents previously stored in this folder were consolidated on 2026-12-25 into the canonical monograph package under `atlas/ANA-000-ALEPH/`. Start there for the mathematics, claim ledger, and historical receipts:

- **Monograph:** [paper.md](../../atlas/ANA-000-ALEPH/paper.md)
- **Claim ledger:** [paper_claim_ledger.md](../../atlas/ANA-000-ALEPH/paper_claim_ledger.md)
- **Consolidation census:** [aleph_ir_consolidation_2026_12_25.md](../../atlas/ANA-000-ALEPH/docs/aleph_ir_consolidation_2026_12_25.md)
- **LFIR R0–R5 / F01–F14 mapping:** [lfir_rf_mapping.md](documentation/lfir_rf_mapping.md)
- **LFIR Stage A+B inventory:** [lfir_stage_ab_inventory.md](documentation/lfir_stage_ab_inventory.md)
- **Python architecture (Clean Arch / DDD / ROP):** [architecture.md](documentation/architecture.md)
- **Rust architecture review (`src/alephir`, `src/aleph`):** [rust_architecture_review.md](documentation/rust_architecture_review.md)

## Three-Runtime Ownership

| Runtime | Path | Role |
| --- | --- | --- |
| **Lean 4 (spec & verification)** | `fm/lean/AlephIR/` + `fm/lean/Aleph/` | Kernel-checked theorems, `ExportIR.lean`, `ReconstructIR.lean`, `DemandCheck.lean`, `KernelCongruence.lean`, `SubstDemand.lean` (`"packages": []`, zero Mathlib). |
| **Rust (computational engine)** | `src/alephir/` + `src/aleph/` | Expression DAG hash-consing, SQLite storage, `dep-fp/v1` inventory core, structural signatures, and finite Aleph core mirror. |
| **Python (orchestration & oracles)** | `omega_engine/alephir/aleph_ir/` | 4-layer Clean Architecture (`domain`, `use_cases`, `infrastructure`, `entrypoints`) with zero top-level re-export shims. |

## Verification Commands

From `omega_engine/alephir`:

```powershell
py -3.12 -m unittest tests.test_clean_architecture_ddd_rop tests.test_component_boundary tests.test_distinction_contract -v
py -3.12 -m unittest tests.test_aleph_ir_v0 tests.test_declaration_audit tests.test_production_defects -v
```

From repository root:

```powershell
py -3.12 omega_engine_operads/skills/governance-clean-arch/scripts/check_inward_dependencies.py
py -3.12 src/alephir/tests/inventory_parity.py --bin src/alephir/target/debug/aleph-ir.exe
py -3.12 fm/lean/Verifications/check_lean_statements.py
```

## Boundaries

- Syntactic law hits and structural-signature clusters are leads (`confidence="syntactic-lead"`), not verified mathematical equivalences.
- A failed replay, parser gap, or missing rule (`F04`/`F06`/`F07`) does not establish a missing primitive (`F10`).
- Aleph IR does not claim to surpass Lean 4 as a proof checker; Lean 4 remains the authority for kernel-checked claims.
