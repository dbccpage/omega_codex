# Omega Engine Operations: Bounded Context & DDD Aggregate Architecture

**Status:** APPROVED ARCHITECTURAL SPECIFICATION INDEX  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Event-Driven Design (EDD)  
**AuthorityEffect:** `None`

---

## 🗺️ Operational Bounded Contexts & Architecture Documents

This directory contains the formal Clean Architecture and Domain-Driven Design (DDD) specifications for the 7 bounded contexts housed within `omega_engine_operations`:

| Document | Bounded Context | Core Aggregate Root | Key Responsibilities |
| :--- | :--- | :--- | :--- |
| **[`01_ddd_job_management_bounded_context.md`](01_ddd_job_management_bounded_context.md)** | **Job Management** | `JobExecution` | Async task dispatching, worker lease state machines, execution barriers, and step budgets. |
| **[`02_ddd_lean_application_bounded_context.md`](02_ddd_lean_application_bounded_context.md)** | **Lean Application** | `LeanProofSession` | Lean 4 Lake compilation, snippet export ($\le 80$ lines), sorry-scans, and axiom honesty audits. |
| **[`03_ddd_paper_iteration_bounded_context.md`](03_ddd_paper_iteration_bounded_context.md)** | **Paper Iteration** | `PaperPackage` | OEARS paper build stages 0–5, LaTeX/Pandoc compilation, claim bijection checks ($\ge 95\%$ coverage). |
| **[`04_ddd_packaging_and_clean_arch_bounded_context.md`](04_ddd_packaging_and_clean_arch_bounded_context.md)** | **Packaging & Clean Arch** | `PackageAuditRoot` | Inward dependency rule enforcement, AST import firewalls, UTF-8 BOM audits, and release packaging. |
| **[`05_ddd_python_development_office_bounded_context.md`](05_ddd_python_development_office_bounded_context.md)** | **Python Dev Office** | `PythonSprintTask` | Sprint story execution, Clean Architecture scaffolding, AST antipattern scanning (PY-01..08). |
| **[`06_ddd_residual_algebra_bounded_context.md`](06_ddd_residual_algebra_bounded_context.md)** | **Residual Algebra** | `ResidualSession` | Directional residual calculation, loss-of-invariance transpositions, and coboundary mass drops. |
| **[`07_ddd_cicd_verification_suite_bounded_context.md`](07_ddd_cicd_verification_suite_bounded_context.md)** | **CI/CD Verification** | `CiVerificationRun` | Local CI gate orchestrator, targeted test runner, and cryptographic receipt emission. |
| **[`omega_engine_components.md`](omega_engine_components.md)** | **Historical Estate Inventory** | (Reference) | Pre-cull 55-crate snapshot retained for provenance; not a current census. |

*(Note: The Symbol Game bounded context lives sovereignly in [`omega_engine/moscow/symbol_game/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_pfp) with its dedicated specifications in [`omega_engine/moscow/symbol_game/documentation/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_pfp/documentation)).*
