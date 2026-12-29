from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .claim_hygiene_v1 import validate_value


class WorkflowComparisonRequestV1(StrictWire):
    schema_version: Literal["oeop.workflow-comparison-request.v1"] = (
        "oeop.workflow-comparison-request.v1"
    )
    profile: Literal["deterministic", "live"] = "deterministic"
    run_id: Annotated[str, Field(pattern="^[a-z][a-z0-9-]{0,63}$")]
    model: str | None = None
    max_cases: Annotated[int, Field(ge=1, le=20)] = 20
    max_calls: Annotated[int, Field(ge=1, le=60)] = 60
    max_cost_microusd: Annotated[int, Field(ge=1, le=5000000)] = 5000000
    max_output_tokens: Annotated[int, Field(ge=1, le=1024)] = 1024

    @model_validator(mode="after")
    def fixed_profile(self):
        if (self.profile == "live") != (self.model is not None):
            raise ValueError("LIVE_MODEL_REQUIRED")
        if self.model is not None and (not self.model.strip() or self.model != self.model.strip()):
            raise ValueError("LIVE_MODEL_REQUIRED")
        return self
