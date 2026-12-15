"""Outbound ports for reading corpus inputs and persisting SCD Type 2 snapshots."""

from __future__ import annotations

from typing import Protocol

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    AtlasFileDescriptor,
    CorpusParitySummary,
    CorpusSnapshot,
    IngestReceipt,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import Refusal, Result


class CorpusSourcePort(Protocol):
    """Port reading derivation_dag.json and top-level atlas/ files."""

    def load_raw_dag(self) -> Result[dict[str, object], Refusal]:
        """Load the parsed derivation_dag JSON mapping."""
        ...

    def list_atlas_files(self) -> Result[tuple[AtlasFileDescriptor, ...], Refusal]:
        """List and digest all top-level atlas files."""
        ...


class CorpusIngestRepositoryPort(Protocol):
    """Port ingesting normalized CorpusSnapshot relvars and querying parity counts."""

    def ingest_snapshot(
        self, snapshot: CorpusSnapshot, recorded_at_iso: str
    ) -> Result[IngestReceipt, Refusal]:
        """Apply idempotent bulk SCD Type 2 diff + insert for snapshot at recorded_at_iso."""
        ...

    def get_parity_summary(self) -> Result[CorpusParitySummary, Refusal]:
        """Query live v_corpus_parity_summary counts."""
        ...
