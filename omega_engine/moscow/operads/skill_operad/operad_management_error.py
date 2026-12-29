from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml


class OperadManagementError(Exception):
    """Base exception for operadic management and morphism violations."""

    pass
