"""Outbound repository ports declared by the pure domain."""

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.ports.ingest_port import (
    CorpusIngestRepositoryPort,
    CorpusSourcePort,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.ports.studio_repository import (
    StudioReadWritePort,
    StudioSchemaAuditPort,
)

__all__ = [
    "CorpusIngestRepositoryPort",
    "CorpusSourcePort",
    "StudioReadWritePort",
    "StudioSchemaAuditPort",
]
