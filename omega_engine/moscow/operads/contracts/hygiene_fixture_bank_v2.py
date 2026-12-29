from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .workflow_comparison_v1 import HygieneFixtureV1, WorkflowComparisonRequestV1


class HygieneFixtureBankV2(StrictWire):
    schema_version: Literal["oeop.claim-hygiene-fixtures.v2"]
    authority_effect: Literal["None"]
    cases: Annotated[list[HygieneFixtureV1], Field(min_length=50, max_length=50)]

    @model_validator(mode="after")
    def categories(self):
        counts = {
            name: sum((c.category == name for c in self.cases))
            for name in ("clean", "prose", "code", "mixed")
        }
        if len({c.case_id for c in self.cases}) != 50 or counts != dict(
            clean=13, prose=13, code=12, mixed=12
        ):
            raise ValueError("FIXTURE_BANK_INVALID")
        return self
