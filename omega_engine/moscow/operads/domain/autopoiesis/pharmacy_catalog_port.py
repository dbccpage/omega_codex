from __future__ import annotations

from typing import Any, Mapping, Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .artifact_location import ArtifactLocation
from .autopoiesis_error import AutopoiesisError
from .mined_antibody import MinedAntibody


class PharmacyCatalogPort(Protocol):
    def load_catalog(self) -> Result[Mapping[str, Any], AutopoiesisError]: ...
    def save_antibody(
        self, antibody: MinedAntibody
    ) -> Result[ArtifactLocation, AutopoiesisError]: ...
    def merge_antibodies(
        self, antibodies: Sequence[MinedAntibody]
    ) -> Result[int, AutopoiesisError]: ...
