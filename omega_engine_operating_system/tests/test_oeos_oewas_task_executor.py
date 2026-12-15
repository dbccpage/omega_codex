"""The OEOS fixture OEWAS executor refuses every task as RUNTIME_RETIRED.

It delegated to the OEWAS runtime, retired with the Python higher-operad
kernel. It still satisfies the executor port: the result is REFUSED, the
resolver is never consulted, and the route-plan digest names the retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_operating_system.adapters.oeop.task_executor import (
    RETIRED_ROUTE_PLAN_DIGEST,
    FixtureOeopTaskExecutor,
)
from omega_engine_operating_system.application import ExecutionDispositionV1
from omega_engine_operating_system.domain import TaskInvariantError, digest_payload


def _resolver_must_not_run(task: object) -> object:
    raise AssertionError("a retired executor must not consult its resolver")


def test_every_task_is_refused_without_consulting_the_resolver() -> None:
    executor = FixtureOeopTaskExecutor(_resolver_must_not_run)
    result = executor.execute(object(), object())
    assert result.disposition is ExecutionDispositionV1.REFUSED
    assert result.finding_codes == ("RUNTIME_RETIRED",)
    assert result.route_plan_digest == RETIRED_ROUTE_PLAN_DIGEST
    assert result.route_plan_digest == digest_payload(
        "omega.oeos.fixture-oewas-retired-route.v1", {"code": "RUNTIME_RETIRED"}
    )
    assert result.inner_receipt_digests == ()
    assert result.output_artifact_digests == ()


def test_diagnostic_reports_the_retirement() -> None:
    diagnostic = FixtureOeopTaskExecutor(_resolver_must_not_run).diagnostic()
    assert diagnostic == {
        "executor_id": "fixture-oewas",
        "fixture_only": True,
        "status": "RUNTIME_RETIRED",
    }


def test_a_non_callable_resolver_is_still_rejected() -> None:
    with pytest.raises(TaskInvariantError):
        FixtureOeopTaskExecutor("not callable")  # type: ignore[arg-type]
