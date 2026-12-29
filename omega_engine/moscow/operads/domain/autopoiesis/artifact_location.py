from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Iterator, Mapping, Protocol, Sequence
from .entities import HarvestSnapshot, MinedAntibody, MinedSkillProposal


class ArtifactLocation(Protocol):
    """An artifact location with no filesystem implementation dependency."""

    def __fspath__(self) -> str: ...
