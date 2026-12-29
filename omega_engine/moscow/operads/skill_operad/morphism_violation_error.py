from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .operad_management_error import OperadManagementError


class MorphismViolationError(OperadManagementError):
    """Raised when an operad morphism violates colour, generator, or ideal preservation."""

    pass
