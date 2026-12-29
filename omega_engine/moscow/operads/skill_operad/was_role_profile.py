from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO


class WASRoleProfile(WASDTO):
    id: str
    actor_kind: str
    maximum_mode: str
