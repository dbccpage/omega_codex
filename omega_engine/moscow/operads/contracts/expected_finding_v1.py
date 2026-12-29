from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .claim_hygiene_v1 import validate_value


class ExpectedFindingV1(StrictWire):
    path: Annotated[str, Field(min_length=1, max_length=512)]
    line: Annotated[int, Field(ge=1)]
    term: Literal[
        "impossible", "universal", "flawless", "perfectly", "fundamentally", "true intelligence"
    ]
