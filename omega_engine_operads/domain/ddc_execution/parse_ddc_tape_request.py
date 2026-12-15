from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any, Sequence


@dataclass(frozen=True)
class ParseDdcTapeRequest:
    source: str | Sequence[dict[str, Any]]
    output_receipt_path: str | None = None
    persist_evidence: bool = True
    evidence_vault_dir: str | None = None
