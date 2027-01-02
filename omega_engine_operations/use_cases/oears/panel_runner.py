# -*- coding: utf-8 -*-
"""Panel review as a Woland paper-review bout.

The panel no longer lists provider names and reports each one as passing. It runs one
bout of the paper-review specialisation over the panel objective; the panel verdict is
that bout's routing terminal, and a bout that does not reach ``CheckPassed`` is not a
pass. Model calls, if any, go through the Woland seats.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, ClassVar

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine.moscow.woland.domain.specialization import SwarmSpecializationV1
from omega_engine.moscow.woland.use_cases.base_swarm.specializations import OmegaEnginePaperReviewSwarm
from omega_engine.moscow.woland.use_cases.base_swarm.woland_swarm import (
    OmegaEngineWolandSwarm,
    bind_woland,
)


class PanelRunnerUseCase:
    """Runs one paper-review panel through a Woland paper-review bout."""

    SPECIALIZATION: ClassVar[SwarmSpecializationV1] = OmegaEnginePaperReviewSwarm.SPECIALIZATION

    def __init__(self, woland: OmegaEngineWolandSwarm) -> None:
        self.woland = bind_woland(woland, self.SPECIALIZATION)

    def execute(
        self, objective: str, task_key: str, *, fixture_mode: bool = True
    ) -> Result[dict[str, Any], Refusal]:
        ran = self.woland.run_bout(objective, task_key, fixture_mode=fixture_mode)
        if isinstance(ran, Err):
            return ran
        bout = ran.value
        return Ok(
            {
                "status": "PASS" if bout.routing_terminal == "CheckPassed" else "NOT_PASSED",
                "routing_terminal": bout.routing_terminal,
                "bout_status": bout.outcome.status,
                "receipt_id": bout.outcome.receipt_id,
                "blockers": list(bout.outcome.authorization_blockers),
                "estate_residuals": [residual.code for residual in bout.estate_residuals],
                "fixture_mode": fixture_mode,
                "authority_effect": "None",
            }
        )


__all__ = ["PanelRunnerUseCase"]
