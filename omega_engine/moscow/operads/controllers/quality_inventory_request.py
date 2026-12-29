from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import TextIO


@dataclass(frozen=True)
class QualityInventoryRequest:
    """Presentation and filesystem inputs for the quality inventory."""

    target: Path | str
    project_root: Path
    policy_path: Path | None = None
    receipt_directory: Path | None = None
    stream: TextIO | None = None
