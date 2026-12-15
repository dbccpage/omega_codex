from __future__ import annotations
import enum
import hashlib
import json
import math
import re
import tempfile
import uuid
from datetime import datetime, timezone
from pathlib import Path
from types import MappingProxyType, TracebackType
from typing import Any
from typing_extensions import Self
from .ddc_trace_logger_support import _default_effect, _get_default_trace_dir, _step_hash


class DdcDialect(str, enum.Enum):
    LEGACY_V1 = "legacy-v1"
    OEARS_V1 = "oears-v1"
    EXPERIMENTAL_Z_V1 = "experimental-z-v1"
