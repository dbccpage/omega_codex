"""Port protocols for PostgreSQL Research Memory synchronization and 384-d embeddings."""

from __future__ import annotations

from typing import Any, Protocol

from ..models import ExportSummary
from ..rop import Refusal, Result


class EmbeddingProviderPort(Protocol):
    """Protocol abstracting dense vector generation for Research Memory claims."""

    @property
    def model_name(self) -> str:
        """Identifier of the configured embedding model."""
        ...

    @property
    def dimensions(self) -> int:
        """Expected fixed embedding vector dimensionality."""
        ...

    def embed_texts(self, texts: list[str]) -> Result[list[list[float]], Refusal]:
        """Compute one fixed-dimension float vector per input string."""
        ...


class PostgresMemorySyncPort(Protocol):
    """Protocol abstracting atomic snapshot sync into PostgreSQL omega_memory.*."""

    def apply_schema(self) -> Result[None, Refusal]:
        """Apply idempotent DDL/RLS/HNSW definitions for omega_memory.*."""
        ...

    def get_existing_claim_embedding_models(self) -> Result[list[str], Refusal]:
        """Return distinct embedding_model labels currently stored on non-null claim embeddings."""
        ...

    def fetch_cached_claim_embeddings(
        self,
        content_hashes: list[str],
        embedding_model: str,
    ) -> Result[dict[str, list[float]], Refusal]:
        """Look up existing non-null embeddings matching both content_sha256 and embedding_model."""
        ...

    def sync_snapshot(
        self,
        summary: ExportSummary,
        cards: list[dict[str, Any]],
        content_hashes_by_claim_id: dict[str, str],
        embeddings_by_claim_id: dict[str, list[float]],
        embedding_model: str | None = None,
        chunks: list[dict[str, Any]] | None = None,
        include_chunks: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        """Atomically upsert one snapshot in PostgreSQL and return measured counts/sizes."""
        ...
