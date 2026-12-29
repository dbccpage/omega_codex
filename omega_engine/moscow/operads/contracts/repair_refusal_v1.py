from __future__ import annotations

import hashlib
import json
from pathlib import PurePosixPath
from typing import Literal
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .ddc_code_repair_v1_support import (
    EXECUTOR_METHODS,
    STAGES,
    assess,
    canonical,
    relative_file,
    sha256,
)
from ._wire import _Wire


class RepairRefusalV1(_Wire):
    code: str = Field(pattern="^[A-Z][A-Z0-9_]{0,79}$")
    message: str
