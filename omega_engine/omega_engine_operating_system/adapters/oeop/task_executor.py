"""Retired: fixture-only OEWAS execution-DAG adapter for the OEOS task kernel.

The adapter delegated a compiled OEWAS plan to `execute_workflow`, which was
built on the Python higher-operad kernel retired in f4c6fcf3 (see
`..kernel_retirement`). It still satisfies the OEOS executor port, but every
execution is REFUSED with the finding `RUNTIME_RETIRED`: the resolver is not
consulted and no plan runs. The route-plan digest names the retirement, not a
plan. The implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

from ...application import (
    CancellationProbe,
    ExecutionDispositionV1,
    ExecutionResultV1,
)
from ...domain import TaskAggregateV1, TaskInvariantError, digest_payload
from ..kernel_retirement import RUNTIME_RETIRED, kernel_retired

_LOCUS = "omega_engine_operating_system.adapters.oeop.task_executor"
RETIRED_ROUTE_PLAN_DIGEST = digest_payload(
    "omega.oeos.fixture-oewas-retired-route.v1", {"code": RUNTIME_RETIRED}
)


class FixtureOeopTaskExecutor:
    """Retired executor: satisfies the port and refuses every task."""

    def __init__(self, resolver: Callable[[TaskAggregateV1], Any]) -> None:
        if not callable(resolver):
            raise TaskInvariantError(
                "INVALID_OEWAS_RESOLVER", "resolver must be callable"
            )
        self._resolver = resolver

    def execute(
        self, task: TaskAggregateV1, cancellation: CancellationProbe
    ) -> ExecutionResultV1:
        del task, cancellation
        refusal = kernel_retired(_LOCUS).unwrap_err()
        return ExecutionResultV1(
            disposition=ExecutionDispositionV1.REFUSED,
            result_digest=digest_payload(
                "omega.oeos.fixture-oewas-refusal.v1", refusal.to_dict()
            ),
            route_plan_digest=RETIRED_ROUTE_PLAN_DIGEST,
            finding_codes=(refusal.code,),
        )

    def diagnostic(self) -> dict[str, object]:
        return {
            "executor_id": "fixture-oewas",
            "fixture_only": True,
            "status": RUNTIME_RETIRED,
        }


__all__ = ["RETIRED_ROUTE_PLAN_DIGEST", "FixtureOeopTaskExecutor"]
