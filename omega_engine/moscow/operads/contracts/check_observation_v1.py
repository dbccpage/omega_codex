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


class CheckObservationV1(_Wire):
    check_id: str
    argv: tuple[str, ...]
    returncode: int
    stdout: str
    stderr: str
    stdout_sha256: str
    stderr_sha256: str
    environment_profile: Literal["woland.ddc-local-checks.v1"] = "woland.ddc-local-checks.v1"
    stdout_truncated: bool = False
    stderr_truncated: bool = False
