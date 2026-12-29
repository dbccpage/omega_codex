from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .operad_management_error import OperadManagementError


class BimoduleActionError(OperadManagementError):
    """Raised when an operadic bimodule action fails typing or carrier bounds."""

    pass
