# Residual Algebra Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/06_ddd_residual_algebra_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Homological Residual Calculus  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Residual Algebra** bounded context (`omega_engine/moscow/woland/domain/residual_algebra`) evaluates directional residuals, loss-of-invariance transpositions, and coboundary residual mass minimization across candidate optimization trajectories.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              Residual Session Aggregate                                │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                        ResidualSession (Aggregate Root)                          │  │
│  │   - session_id: ResidualSessionId                                                │  │
│  │   - carrier_state: CarrierStateVector                                            │  │
│  │   - residual_vector: ResidualVector                                              │  │
│  │   - residual_mass: ResidualMass (L1 / L2 norm)                                   │  │
│  │   - symmetry_group: SymmetryGroupDescriptor                                      │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │   CoboundaryCandidate (Ent) ││   Strongly-Typed VOs      │            │
│                │ - candidate_id: CandId      ││ - ResidualSessionId (VO)  │            │
│                │ - delta_mass: MassDrop      ││ - ResidualMass (VO)       │            │
│                │ - restored_symmetries: list ││ - CarrierStateVector (VO) │            │
│                │ - witness_hash: Hash        ││ - SymmetryGroupName (VO)  │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `ResidualSession`

- **Identity**: `ResidualSessionId` (e.g. `res:sha256:...`).
- **Invariants**:
  - Exact Zero Property: `residual_mass == 0` if and only if state vector lies strictly in the invariant subspace.
  - Projector Purity: Projection operators $P: C \to C$ must be pure idempotent endomorphisms ($P(P(x)) = P(x)$) computing zero functionals.
  - Monotonicity: Admissible coboundary updates must satisfy $\Delta \text{Mass} \ge 0$.
- **Domain Methods**:
  - `compute_residual(projector: ProjectorPort) -> Result[ResidualVector, Refusal]`
  - `evaluate_coboundary_candidate(candidate: CoboundaryCandidate) -> Result[ResidualMassDrop, Refusal]`
  - `seal_residual_receipt() -> Result[ResidualReceipt, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`ResidualSessionId`**: Strongly-typed identifier for the residual optimization run.
- **`ResidualMass`**: Non-negative floating point with exact comparison logic.
- **`CarrierStateVector`**: Immutable coordinate vector in finite state space.

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/residual_algebra/ports.py`)

```python
class ProjectorPort(Protocol):
    def project(self, carrier: CarrierStateVector) -> Result[CarrierStateVector, Refusal]: ...

class SymmetryEvaluatorPort(Protocol):
    def evaluate_symmetries(self, vector: CarrierStateVector) -> Result[Sequence[SymmetryGroupName], Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/residual_algebra/`)

- `NumpyProjectorAdapter`: High-performance matrix projection operator.
- `SymbolicCoboundaryAdapter`: Exact rational coboundary calculator.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_NON_IDEMPOTENT_PROJECTOR`: Projector failed idempotence test $P(P(x)) \ne P(x)$.
- `REFUSAL_RESIDUAL_INCREASE`: Coboundary candidate increased total residual defect mass.
- `REFUSAL_SYMMETRY_GROUP_INCOMPATIBLE`: Operator violates declared symmetry group transformations.
