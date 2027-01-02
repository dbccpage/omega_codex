# Python Development Office Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/05_ddd_python_development_office_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Principal Python Engineering  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Python Development Office** bounded context (`omega_engine/moscow/operads/domain/python_development_office`) manages principal-grade Python engineering workflows, sprint task execution, automated antipattern detection (PY-01 through PY-08), and Clean Architecture module scaffolding.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                          Python Sprint Task Aggregate                                  │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                        PythonSprintTask (Aggregate Root)                         │  │
│  │   - task_id: SprintTaskId                                                        │  │
│  │   - story_key: StoryKey                                                          │  │
│  │   - code_diff: CodeDiffPayload                                                   │  │
│  │   - antipattern_status: AntipatternScanStatus                                    │  │
│  │   - test_suite_result: TestSuiteResult                                           │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │  AntipatternFinding (Entity)││   Strongly-Typed VOs      │            │
│                │ - finding_id: FindingId     ││ - SprintTaskId (VO)       │            │
│                │ - rule_code: AntipatternCode││ - StoryKey (Value Object) │            │
│                │ - file_path: SourcePath     ││ - AntipatternCode (VO)    │            │
│                │ - line_number: int          ││ - TestPassRate (VO)       │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `PythonSprintTask`

- **Identity**: `SprintTaskId` (e.g. `sprint:story-402:task-01`).
- **Invariants**:
  - Zero Antipattern Policy: Diff cannot contain bare `except:`, `eval()`, `exec()`, hardcoded secrets, or index-loop antipatterns (`PY-05`).
  - Immutability: Domain models must be `@dataclass(frozen=True)` with exact-type equality.
  - Return Type Discipline: Use-case methods must declare `Result[T, Refusal]` return types with zero domain exceptions.
- **Domain Methods**:
  - `scan_for_antipatterns(scanner: AntipatternScannerPort) -> Result[AntipatternScanStatus, Refusal]`
  - `verify_targeted_tests(runner: TestRunnerPort) -> Result[TestSuiteResult, Refusal]`
  - `apply_code_change(patch: CodeDiffPayload) -> Result[AppliedReceipt, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`SprintTaskId`**: Unique identifier for sprint stories and code tasks.
- **`AntipatternCode`**: Closed enum (`PY_01_BARE_EXCEPT`, `PY_02_EVAL_EXEC`, `PY_03_SECRETS`, `PY_04_DEBUG_FLAG`, `PY_05_INDEX_LOOP`, `PY_06_PRIMITIVE_OBSESSION`, `PY_07_CROSS_CLASS_EQUALITY`, `PY_08_EXCEPTION_DRIVEN_FLOW`).

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/python_development_office/ports.py`)

```python
class AntipatternScannerPort(Protocol):
    def scan_diff(self, diff: CodeDiffPayload) -> Result[Sequence[AntipatternFinding], Refusal]: ...

class PythonTestRunnerPort(Protocol):
    def run_targeted_test(self, test_path: SourcePath) -> Result[TestSuiteResult, Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/python_development_office/`)

- `AstAntipatternScannerAdapter`: AST visitor detecting syntax and pattern violations.
- `PytestSubprocessAdapter`: Scoped runner executing isolated unit tests.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_ANTIPATTERN_DETECTED`: Code diff contains forbidden Python antipatterns.
- `REFUSAL_TESTS_FAILED`: Targeted unit test suite failed execution.
- `REFUSAL_UNBOUNDED_TEST_SWEEP`: Attempted whole-suite test sweep violating test execution invariant.
