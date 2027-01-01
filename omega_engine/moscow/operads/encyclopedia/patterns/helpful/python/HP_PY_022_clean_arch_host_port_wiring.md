---
pattern_id: HP_PY_022
name: clean_arch_host_port_wiring
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_022_unwired_application_port_fallback_crash
language: python
authority_effect: None
---

# Helpful Pattern: Clean Architecture Host Port Wiring (`HP_PY_022`)

## Description

Application use-case and query handlers define abstract runtime ports (`WorkflowValidationRuntimePort`), while concrete infrastructure adapters (`NativeWorkflowHostAdapter`) wrap sovereign native binaries (`RustSymbolGameHost`). Composition roots explicitly instantiate and inject adapters into handlers, while handlers provide backward-compatible fallback hooks to ensure fail-closed execution without broken entry points.

## Implementation Pattern

```python
# 1. Application Layer (Port & Handler)
from abc import ABC, abstractmethod
from typing import Any, Mapping
from omega_engine_operations.domain.rop.result import Result


class WorkflowValidationRuntimePort(ABC):
    @abstractmethod
    def invoke_runtime(
        self, action: str, payload: Mapping[str, Any]
    ) -> Result[Any, Any]: ...


class ValidateWorkflowsHandler:
    def __init__(self, host: WorkflowValidationRuntimePort | None = None) -> None:
        self._host = host

    def handle(self, query: Any) -> Any:
        runtime = (
            self._host
            if self._host is not None
            else RustSymbolGameHost()
        )
        return runtime.invoke_runtime("workflow_graph", query)


# 2. Composition Root (CLI / Bootstrap)
from omega_engine_operads.application.queries.validate_workflows import (
    ValidateWorkflowsHandler,
)
from omega_engine_operads.infrastructure.operad.native_host_workflow_adapter import (
    NativeWorkflowHostAdapter,
)

validate_handler = ValidateWorkflowsHandler(NativeWorkflowHostAdapter())
```

## Benefits

- Adheres to Clean Architecture dependency inversion principle.
- Retains testability: callers and test fixtures can inject custom or mock ports without monkeypatching module globals.
- Keeps composition roots as the single location responsible for assembling adapters and handlers.
- Preserves backwards-compatible test monkeypatch seams (`monkeypatch.setattr(owner.RustSymbolGameHost, ...)`) by retaining module-level imported class symbols.
- Enforces `RULE_CLEAN_ARCH_APPLICATION_PORT_WIRING_AND_SEAM_PARITY_001`.

