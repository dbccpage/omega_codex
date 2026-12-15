"""Cognitive-operations binding for the P4 observation budget.

``observation_cost::solve`` is unexposed, and ``realizable_observation`` has
no production owner on the legacy pair path. ActionObservationRequest uses
the separate version-2 native action-set owner.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping

from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p4_observation_budget.adapter import (
    OBSERVATION_COST_SOLVE_OWNER,
    WdpObservationPlanner,
)
from omega_engine_applications.wdp_products.p4_observation_budget.contracts import (
    CompletionTarget,
    Instrument,
)
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.use_cases.observation_budget_planner import (
    ObservationBudgetRequest,
    ActionObservationRequest,
)

REALIZABLE_OBSERVATION_OWNER = "omega_wdp::realizable_observation"


class WdpObservationBudgetAdapter:
    """Binds the product planner to cognitive_operations without a paper import."""

    def __init__(self, native_action_host=None):
        self.native_action_host = native_action_host

    def plan_and_verify(
        self, request: ObservationBudgetRequest | ActionObservationRequest
    ) -> Result[dict[str, object], Refusal]:
        if isinstance(request, ActionObservationRequest):
            if not isinstance(request.payload, Mapping):
                return Err(
                    Refusal(RefusalCode.UNSUPPORTED_SUBJECT, "action payload must be a mapping")
                )
            verdict = WdpObservationPlanner().plan_actions(
                dict(request.payload), native_host=self.native_action_host
            )
            if isinstance(verdict, TypedRefusal):
                return Err(
                    Refusal(RefusalCode.EXECUTION_UNAVAILABLE, f"{verdict.code}: {verdict.reason}")
                )
            return Ok(verdict)
        instruments = tuple(
            Instrument(instrument_id=key, price=value)
            for key, value in request.instrument_prices.items()
        )
        target = CompletionTarget(kind="raw", pairs_to_separate=request.pairs_to_separate)
        verdict = WdpObservationPlanner(request.outcome_map).plan(instruments, target)
        future = (
            "preserve_future_operations" if request.preserve_future_operations else "answers_only"
        )
        if (
            not isinstance(verdict, TypedRefusal)
            or verdict.code != "native_owner_unexposed"
            or OBSERVATION_COST_SOLVE_OWNER not in verdict.reason
        ):
            return Err(
                Refusal(
                    RefusalCode.EXECUTION_UNAVAILABLE,
                    (
                        f"observation planner did not expose {OBSERVATION_COST_SOLVE_OWNER}; "
                        f"missing owner {REALIZABLE_OBSERVATION_OWNER}; "
                        f"request={future}; authority_effect=None"
                    ),
                )
            )
        return Err(
            Refusal(
                RefusalCode.EXECUTION_UNAVAILABLE,
                (
                    f"{verdict.code}: {verdict.reason}; "
                    f"missing owner {REALIZABLE_OBSERVATION_OWNER}; "
                    f"request={future}; authority_effect=None"
                ),
            )
        )
