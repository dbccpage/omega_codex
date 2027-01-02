"""The live OEWAS skill path is retired with the Python higher-operad kernel.

Workflow compilation and execution now refuse with RUNTIME_RETIRED.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import compile_workflow, execute_workflow
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )
