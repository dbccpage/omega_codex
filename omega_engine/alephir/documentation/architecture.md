# Aleph IR Python Architecture (Clean Arch, DDD, ROP)

**AuthorityEffect:** None. Describes the 4-layer refactoring of `omega_engine/alephir/aleph_ir/` and its mapping to the monograph in [paper.md](../../../atlas/ANA-000-ALEPH/paper.md).

## 1. Layer Dependency Rule

Dependencies point strictly inward (`RULE_CLEAN_ARCH_INWARD_001`):

```text
entrypoints/  ──►  infrastructure/  ──►  use_cases/  ──►  domain/
     │                                                        ▲
     └────────────────────────────────────────────────────────┘
```

- **Zero re-export shims (`RULE_CLEAN_ARCH_NO_SHIMS_001`):** `aleph_ir/__init__.py` exports nothing (`__all__ = []`). Every caller and test imports directly from its canonical layer path.
- **Automated fitness gate:** [test_clean_architecture_ddd_rop.py](../tests/test_clean_architecture_ddd_rop.py) parses every module AST and fails if `domain/` imports outer layers or infra libs (`sqlite3`, `subprocess`, `os`, `shutil`, `tempfile`, `argparse`, `httpx`, `psycopg`, `psycopg2`), or if `use_cases/` imports `infrastructure`, `entrypoints`, `sqlite3`, `subprocess`, or `argparse`.

## 2. Layer Inventory

| Layer | Modules | Responsibility |
| --- | --- | --- |
| `aleph_ir/domain/` | `rop.py`, `value_objects.py`, `ports.py`, `module_identity.py`, `component_boundary.py`, `ir.py`, `schemas.py`, `export_receipt.py`, `obstruction.py`, `refine.py`, `lift_forget.py`, `distinction_contract.py`, `generalize.py`, `compression.py`, `transport_ir.py`, `detect.py`, `evaluate.py` | Pure mathematical logic, immutable Value Objects, Protocol ports, ROP outcome algebra, LFIR enums (`R0`–`R5`, `F01`–`F14`). Zero I/O, SQLite, subprocess, or CLI imports. |
| `aleph_ir/use_cases/` | `omega_compress.py`, `llr.py`, `experiments.py`, `declaration_search.py` | Thin application orchestration depending only on `domain/`. External checkers enter via injected `domain.ports` Protocols. |
| `aleph_ir/infrastructure/` | `lean_demand_checker.py`, `engine_client.py`, `inventory.py`, `index.py`, `corpus.py`, `corpus_pipeline.py`, `expr_dag.py`, `expr_dag_build.py`, `expr_dag_codec.py`, `pg_dag_bridge.py`, `verify.py`, `reconstruction.py`, `conditions.py`, `declaration_audit.py`, `retrieval_eval.py`, `production.py`, `worker.py`, `converge.py` | Concrete SQLite, subprocess, Git, Lean CLI, and Rust IPC adapters. |
| `aleph_ir/entrypoints/` | `ball.py`, `detect_cli.py`, `evaluate_cli.py`, `declaration_search_cli.py` | CLI argument parsing and composition roots only. |

## 3. DDD Value Objects & Ports

All core Value Objects in `domain/value_objects.py`, `domain/rop.py`, `domain/component_boundary.py`, and `use_cases/llr.py` are `@dataclass(frozen=True, eq=False)` with exact-type equality guards (`RULE_VO_EXACT_TYPE_EQUALITY_001`):

- `ModuleIdentity`, `Sha256Digest`, `NodeKey`, `ToolchainVersion`, `DemandContract`
- `Component` (preserving quoted vs plain module components)
- `OccurrenceSelection` (Fin-bounded selector rejecting booleans and out-of-bounds indices)
- `ReconstructionLevel` (`R0`–`R5`) and `FailureClass` (`F01`–`F14`) matching [lfir_rf_mapping.md](lfir_rf_mapping.md)

Dependency Inversion ports in `domain/ports.py`:

- `LeanDemandCheckerPort` (implemented by `infrastructure.lean_demand_checker.SubprocessLeanDemandChecker`)
- `EngineRunnerPort`, `InventoryRepositoryPort`, `CorpusRepositoryPort`, `LeanVerifierPort`

## 4. Railway-Oriented Programming (ROP)

`domain/rop.py` provides immutable `Ok[T]`, `Err[E]`, `Refusal[R]`, `DomainError`, `RefusalRecord`, and `sequence`, with `map`, `bind`/`and_then`, `map_err`, and `or_else`.

- Mirrors the five-way Rust outcome separation in `src/alephir/src/outcome.rs` (`Accepted`, `Obstructed`, `Refused`, `Unresolved`, `BudgetExhausted` vs `EngineError`).
- ROP entrypoints are wired on `obstruction.find_obstructions_result`, `refine.refine_partition_result`, `omega_compress.compress_under_demand_result`, `llr.OccurrenceSelection.create`, and `engine_client.run_checked`.
- Existing exception-raising legacy functions remain inside `domain/` and `infrastructure/` as differential oracles pending incremental migration to `Result` returns and Rust consolidation (`src/alephir/`).

## 5. Monograph Concept-to-Code Crosswalk

| Monograph Concept (`ANA-000-ALEPH`) | Python Module | Lean 4 Owner |
| --- | --- | --- |
| Witnessed distinction & report fibers | `domain/obstruction.py`, `domain/distinction_contract.py` | `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` |
| Coarsest stable refinement | `domain/refine.py`, `use_cases/omega_compress.py` | `fm/lean/AlephIR/DemandCheck.lean`, `Aleph/0.8.1.0.9.MarkedPartition.lean` |
| Lift / Forget & residual tags | `domain/lift_forget.py`, `domain/compression.py` | `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean` |
| Last-literal report & occurrence selection | `use_cases/llr.py`, `llr/` | `fm/lean/Aleph/0.8.1.0.0`–`0.8.1.0.8` |
| Component boundary (quoting collision) | `domain/component_boundary.py`, `domain/module_identity.py` | `atlas/ANA-000-ALEPH/lean4/ComponentBoundary.lean` |
| Kernel congruence & substitution demand | `infrastructure/reconstruction.py` | `fm/lean/AlephIR/KernelCongruence.lean`, `SubstDemand.lean` |
