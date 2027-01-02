"""Typed council notice a Woland run can emit. AuthorityEffect: None.

This module imports nothing from governance. The motion bytes follow the same
canonical JSON rule the councils use, so a later check can recompute the digest.
A notice is a proposal for convening. It grants no standing and is not a council decision.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from typing import Protocol

from omega_engine_operations.domain.rop.result import Refusal, Result

NOTICE_COUNCILS = ("cc", "logos", "nous", "technitai")
NOTICE_PATH_PREFIXES = ("omega_engine_woland/",)


def _excluded(path: str) -> bool:
    normal = path.replace("\\", "/")
    return normal.startswith("_ic/") or "/_ic/" in f"/{normal}"


def notice_path_kept(path: str) -> bool:
    normal = path.replace("\\", "/")
    if _excluded(normal):
        return False
    return any(normal.startswith(prefix) for prefix in NOTICE_PATH_PREFIXES)


@dataclass(frozen=True)
class NoticeSnapshotV1:
    """What the notice port observed before the bout. AuthorityEffect: None."""

    index_text: str = ""


@dataclass(frozen=True)
class CouncilNoticeV1:
    notice_id: str
    run_key: str
    changed_paths: tuple[str, ...]
    addressed_councils: tuple[str, ...]
    motion_text: str
    motion_sha256: str
    authority_effect: str = "None"

    @classmethod
    def build(cls, *, run_key: str, changed_paths: tuple[str, ...]) -> CouncilNoticeV1:
        payload = {
            "addressed_councils": list(NOTICE_COUNCILS),
            "authority_effect": "None",
            "changed_paths": list(changed_paths),
            "run_key": run_key,
        }
        motion_text = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        motion_sha256 = hashlib.sha256(motion_text.encode()).hexdigest()
        return cls(
            notice_id=f"woland-notice-{motion_sha256[:16]}",
            run_key=run_key,
            changed_paths=tuple(changed_paths),
            addressed_councils=NOTICE_COUNCILS,
            motion_text=motion_text,
            motion_sha256=motion_sha256,
        )


class CouncilNoticePort(Protocol):
    def before_run(self) -> Result[NoticeSnapshotV1, Refusal]: ...

    def after_run(
        self, snapshot: NoticeSnapshotV1, *, run_key: str
    ) -> Result[CouncilNoticeV1 | None, Refusal]: ...


__all__ = [
    "NOTICE_COUNCILS",
    "NOTICE_PATH_PREFIXES",
    "CouncilNoticePort",
    "CouncilNoticeV1",
    "NoticeSnapshotV1",
    "notice_path_kept",
]
