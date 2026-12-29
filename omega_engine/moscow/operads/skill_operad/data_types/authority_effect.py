from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)

class AuthorityEffect(str, Enum):
    """Authority effect of the artifact; invariant across the workspace as 'None' or 'none'."""
    NONE = "None"
    none = "none"

