from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator


class WASDTO(BaseModel):
    model_config = ConfigDict(extra="forbid", populate_by_name=True)
