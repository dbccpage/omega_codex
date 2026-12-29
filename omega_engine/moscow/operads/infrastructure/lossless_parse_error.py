from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml
from .lossless_skill_parser_support import FENCE, parse_bytes, parse_path, round_trips


class LosslessParseError(RuntimeError):
    """A typed refusal naming what could not be partitioned."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
