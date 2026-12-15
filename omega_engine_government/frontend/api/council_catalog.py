"""Read-only catalog of the canonical councils for the dashboard list.

Reads ``anomalon_councils/documentation/councils.yaml`` and returns one summary row
per council. It starts no meeting and casts no ballot: the meeting runtime is OEGOV003
(``council_decisions.py``). A missing or malformed canon file raises
``CouncilCatalogError``; the catalog never answers an empty list for a file it could not
read.

AuthorityEffect: None.
"""

from __future__ import annotations

from functools import lru_cache
from pathlib import Path
from typing import Any

import yaml

CANON_FILE = (
    Path(__file__).resolve().parents[2] / "anomalon_councils" / "documentation" / "councils.yaml"
)


class CouncilCatalogError(Exception):
    """The council canon could not be read; ``code`` is the typed refusal."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


@lru_cache(maxsize=1)
def _load_councils(canon_file: Path) -> tuple[dict[str, Any], ...]:
    try:
        text = canon_file.read_text(encoding="utf-8")
    except OSError as exc:
        raise CouncilCatalogError("COUNCIL_CANON_UNREADABLE", f"{canon_file}: {exc}") from exc
    try:
        data = yaml.safe_load(text)
    except yaml.YAMLError as exc:
        raise CouncilCatalogError("COUNCIL_CANON_INVALID", f"{canon_file}: {exc}") from exc
    councils = data.get("councils") if isinstance(data, dict) else None
    if not isinstance(councils, list) or not councils:
        raise CouncilCatalogError(
            "COUNCIL_CANON_INVALID", f"{canon_file}: no non-empty 'councils' list"
        )
    if not all(isinstance(council, dict) for council in councils):
        raise CouncilCatalogError("COUNCIL_CANON_INVALID", f"{canon_file}: a council is not a mapping")
    return tuple(councils)


def list_councils(canon_file: Path = CANON_FILE) -> list[dict[str, Any]]:
    """One summary row per council in the canon, in canon order."""
    return [
        {
            "id": council.get("id"),
            "name": council.get("name"),
            "level": council.get("level"),
            "domain": council.get("domain"),
            "location": council.get("location"),
            "member_count": len(council.get("members") or {}),
        }
        for council in _load_councils(canon_file)
    ]
