from __future__ import annotations

"""One local, supplied-candidate DDC attempt. No admission or mathematical score."""
import hashlib
import json
from pathlib import PurePosixPath
from typing import Literal
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .ddc_code_repair_v1_support import STAGES
from .ddc_code_repair_v1_support import EXECUTOR_METHODS
from .ddc_code_repair_v1_support import canonical
from .ddc_code_repair_v1_support import sha256
from .ddc_code_repair_v1_support import relative_file
from ._wire import _Wire
from .local_check_v1 import LocalCheckV1
from .code_repair_request_v1 import CodeRepairRequestV1
from .repair_refusal_v1 import RepairRefusalV1
from .check_observation_v1 import CheckObservationV1
from .repair_state_v1 import RepairStateV1
from .repair_terminal_v1 import RepairTerminalV1
from .repair_operation_wire_v1 import RepairOperationWireV1
from .ddc_code_repair_v1_support import assess
