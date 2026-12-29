from __future__ import annotations

from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .artifact_location import ArtifactLocation
from .autopoiesis_error import AutopoiesisError
from .harvest_snapshot import HarvestSnapshot


class HarvestVaultPort(Protocol):
    def put_file(
        self, content_bytes: bytes, expected_sha256: str
    ) -> Result[bool, AutopoiesisError]: ...
    def get_file(self, sha256: str) -> Result[bytes | None, AutopoiesisError]: ...
    def save_snapshot(
        self, snapshot: HarvestSnapshot
    ) -> Result[ArtifactLocation, AutopoiesisError]: ...
    def list_snapshots(self) -> Result[Sequence[str], AutopoiesisError]: ...
    def get_snapshot(
        self, snapshot_id: str
    ) -> Result[HarvestSnapshot | None, AutopoiesisError]: ...
