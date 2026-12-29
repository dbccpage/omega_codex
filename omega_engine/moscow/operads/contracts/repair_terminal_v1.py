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
from .repair_state_v1 import RepairStateV1
from ._wire import _Wire


class RepairTerminalV1(_Wire):
    schema_version: Literal["oeop.ddc-code-repair-terminal.v1"] = "oeop.ddc-code-repair-terminal.v1"
    state: RepairStateV1
    authority_effect: Literal["None"] = "None"
    admission: Literal["Unadmitted"] = "Unadmitted"
    production_activation: Literal["HOLD"] = "HOLD"
    evidence_scope: Literal["FIXED_LOCAL_COMMANDS"] = "FIXED_LOCAL_COMMANDS"
    mathematical_measurement: Literal["NOT_MEASURED"] = "NOT_MEASURED"
