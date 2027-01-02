"""Load and validate wave records through an injected reader.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from omega_engine_governance.domain.actor_corpus.basis_corpus_wave import (
    is_wave_record,
    validate_wave_record,
)


def load_wave_records(
    paths: Iterable[Path],
    *,
    read_records: Callable[[Path], Iterable[dict[str, Any]]],
) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    for path in paths:
        for obj in read_records(path):
            if not is_wave_record(obj):
                continue
            validate_wave_record(obj, source=str(path))
            records.append(obj)
    return records
