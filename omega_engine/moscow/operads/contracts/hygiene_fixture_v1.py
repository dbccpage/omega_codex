from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .claim_hygiene_v1 import validate_value
from .expected_finding_v1 import ExpectedFindingV1


class HygieneFixtureV1(StrictWire):
    case_id: Annotated[str, Field(pattern="^[a-z][a-z0-9-]{0,63}$")]
    category: Literal["clean", "prose", "code", "mixed"]
    paper: dict[str, str]
    code: dict[str, str]
    expected: Annotated[list[ExpectedFindingV1], Field(max_length=1024)]

    @model_validator(mode="after")
    def fixture_inputs(self):
        validate_value("paper", self.paper)
        validate_value("code", self.code)
        identities = [(e.path, e.line, e.term) for e in self.expected]
        if len(identities) != len(set(identities)) or any(
            (e.path not in self.paper and e.path not in self.code for e in self.expected)
        ):
            raise ValueError("FIXTURE_EXPECTATION_INVALID")
        return self
