from __future__ import annotations

from typing import Mapping, Protocol
from omega_engine_operations.domain.rop.result import Result
from .artifact_location import ArtifactLocation
from .autopoiesis_error import AutopoiesisError
from .harvest_source_file import HarvestSourceFile


class HarvestSourcePort(Protocol):
    """Materialize source bytes; clear only an exact verified inventory."""

    def resolve(self, source: ArtifactLocation | str) -> Result[str, AutopoiesisError]: ...
    def read_directory(
        self, root: str
    ) -> Result[tuple[HarvestSourceFile, ...], AutopoiesisError]: ...
    def clear_verified(
        self, root: str, expected: Mapping[str, str]
    ) -> Result[int, AutopoiesisError]: ...
