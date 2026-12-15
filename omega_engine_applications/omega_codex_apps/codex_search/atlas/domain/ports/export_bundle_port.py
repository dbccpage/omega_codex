"""Port protocols and bundle metadata for snapshot export reading and writing."""

from __future__ import annotations

from contextlib import AbstractContextManager
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Protocol

from ..models import ExportSummary
from ..rop import Refusal, Result


@dataclass(frozen=True)
class ValidatedExportBundle:
    """Validated export directory descriptor returned before DB ingestion."""

    summary: ExportSummary
    snapshot_revision: str
    cards_path: Any
    sections_path: Any
    chunks_path: Any
    manifest_path: Any
    v2_paths: dict[str, Any] = field(default_factory=dict)


class ExportBundleReaderPort(Protocol):
    """Protocol for validating and streaming verified export JSONL bundles."""

    def validate_bundle(self, export_dir: Any) -> Result[ValidatedExportBundle, Refusal]:
        ...

    def stream_verified_lines(
        self, path: Any, expected_digest: str
    ) -> AbstractContextManager[Iterable[str]]:
        ...


class ExportBundleWriterPort(Protocol):
    """Protocol for writing exported JSONL, TSV, and export_summary.json files."""

    def write_snapshot_export(
        self,
        out_dir: Any,
        summary: dict[str, Any],
        sections_jsonl: Iterable[str],
        chunks_jsonl: Iterable[str],
        cards_jsonl: Iterable[str],
        manifest_jsonl: Iterable[str],
        manifest_tsv_rows: Iterable[list[Any]],
    ) -> Result[dict[str, Any], Refusal]:
        ...

    def open_export_streams(self, out_dir: Any) -> AbstractContextManager[Any]:
        ...
