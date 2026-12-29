from __future__ import annotations

import hashlib
import json
from pathlib import PurePosixPath
from typing import Literal
from pydantic import BaseModel, ConfigDict, Field, model_validator

STAGES = ("C", "R", "E", "I", "M", "T")
EXECUTOR_METHODS = tuple(
    zip(STAGES, ("capture", "observe", "evaluate", "incorporate", "disposition", "terminal"))
)


def canonical(value: object) -> bytes:
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("ascii")


def sha256(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def relative_file(value: str) -> str:
    path = PurePosixPath(value)
    parts = value.split("/")
    if (
        not value
        or path.is_absolute()
        or any((c in value for c in "\\:\x00\r\n\t"))
        or any(
            (
                p in {"", ".", ".."} or p.casefold() == ".git" or p.endswith((".", " "))
                for p in parts
            )
        )
        or any(
            (
                p.split(".")[0].upper()
                in {
                    "CON",
                    "PRN",
                    "AUX",
                    "NUL",
                    *[f"COM{i}" for i in range(1, 10)],
                    *[f"LPT{i}" for i in range(1, 10)],
                }
                for p in parts
            )
        )
    ):
        raise ValueError("SOURCE_PATH_REFUSED")
    return value


def assess(state: RepairStateV1) -> str:
    if state.refusal is not None:
        return "REFUSED"
    before = {row.check_id for row in state.baseline if row.returncode != 0}
    after = {row.check_id for row in state.after if row.returncode != 0}
    if after - before:
        return "REGRESSION"
    if not before:
        return "NO_REPAIR_NEEDED"
    if not after and state.changed_paths:
        return "REPAIRED"
    return "PARTIAL" if after < before else "INEFFECTIVE"


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .repair_state_v1 import RepairStateV1
