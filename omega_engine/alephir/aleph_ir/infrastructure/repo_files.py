"""Read-only repository file port (infrastructure).

AuthorityEffect: None.

Use cases that inspect repository sources (`use_cases.experiments`) take
this port instead of opening files; a test can pass any object with
the same two methods.
"""
from __future__ import annotations

from pathlib import Path


class RepoFiles:
    """Relative-path reads under one repository root."""

    def __init__(self, root: Path | str) -> None:
        self.root = Path(root)

    def has_file(self, rel: str) -> bool:
        return (self.root / rel).is_file()

    def text_of(self, rel: str) -> str:
        """UTF-8 text of `rel`, or "" when it is not a file."""
        path = self.root / rel
        return path.read_text(encoding="utf-8") if path.is_file() else ""
