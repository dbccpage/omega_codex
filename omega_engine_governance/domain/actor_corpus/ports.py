"""Ports for council actor, skill, and wave inventories.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Protocol

from .social_graph import Actor


class ActorCorpusPort(Protocol):
    def corpus(self, repo_root: Path) -> tuple[list[Actor], dict[str, list[str]]]: ...

    def actors(self, repo_root: Path) -> list[Actor]: ...

    def skills(self, repo_root: Path, host: str = "omega_engine_operads") -> list[str]: ...
