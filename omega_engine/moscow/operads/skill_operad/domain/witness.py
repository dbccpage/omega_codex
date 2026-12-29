from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple


class Witness:
    """Protocol / base class for any kill or falsifying witness."""

    def kills(self, candidate: object) -> bool:
        return True

    def describe(self) -> str:
        return "Witness"
