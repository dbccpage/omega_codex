"""Thin adapter to the native fsynced, single-writer Woland journal.

Torn lines remain typed JOURNAL_LINE_UNREADABLE entries. AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort

from ..domain.bout_journal import BoutJournalEntryV1, UnterminatedBoutV1
from ..infrastructure.native import invoke, value
from ..use_cases.bout_recovery import (
    BoutJournalInspectionV1,
    inspect_bout_journal,
    reconcile_crashed_bouts,
)

_LOCUS = "omega_engine_woland.infrastructure.bout_journal_store"


def _entry(record: dict) -> BoutJournalEntryV1:
    parsed = dict(record)
    parsed["detail"] = tuple(tuple(pair) for pair in parsed["detail"])
    return BoutJournalEntryV1(**parsed)


class JsonlBoutJournal:
    """Each native append returns only after flushing and fsync."""

    def __init__(self, path: Path | str) -> None:
        self._path = Path(path)

    @classmethod
    def for_repository(cls, repo_root: Path | str) -> JsonlBoutJournal:
        root = Path(repo_root)
        permanent = root / "_ic/nara/permanent_records/bout_journal.jsonl"
        if permanent.exists():
            return cls(permanent)
        darpa_perm = root / "_ic/nara/permanent_records/darpa/woland/bout_journal.jsonl"
        if darpa_perm.exists():
            return cls(darpa_perm)
        woland_live = root / "_ic/woland/bout_journal.jsonl"
        if woland_live.exists():
            return cls(woland_live)
        darpa_legacy = root / "_ic/darpa/woland/bout_journal.jsonl"
        if darpa_legacy.exists():
            return cls(darpa_legacy)
        return cls(woland_live)

    @property
    def path(self) -> Path:
        return self._path

    def append(self, entry: BoutJournalEntryV1) -> Result[None, Refusal]:
        try:
            if type(entry) is not BoutJournalEntryV1 or entry.authority_effect != "None":
                raise ValueError("journal append requires a non-authoritative typed entry")
            return invoke("journal_append", path=str(self._path), entry=asdict(entry))
        except Exception as exc:
            return Err(Refusal("BOUT_JOURNAL_UNAVAILABLE", str(exc), _LOCUS))

    def read_all(self) -> Result[tuple[BoutJournalEntryV1, ...], Refusal]:
        try:
            result = invoke("journal_read", path=str(self._path))
            if isinstance(result, Err):
                return result
            if not isinstance(result, Ok) or type(result.value) not in (tuple, list):
                raise TypeError("native journal returned an invalid entry list")
            return Ok(tuple(_entry(record) for record in result.value))
        except Exception as exc:
            return Err(Refusal("BOUT_JOURNAL_UNAVAILABLE", str(exc), _LOCUS))

    def inspect(self) -> Result[BoutJournalInspectionV1, Refusal]:
        return inspect_bout_journal(self, native_support=DefaultNativeOperationPort())

    def reconcile(self) -> Result[tuple[UnterminatedBoutV1, ...], Refusal]:
        """Explicit operator closure; requires that no other writer is active."""
        return reconcile_crashed_bouts(self, native_support=DefaultNativeOperationPort())


def _parse_line(number: int, line: bytes) -> BoutJournalEntryV1:
    return _entry(value("journal_parse_line", number=number, line_hex=line.hex()))


__all__ = ["JsonlBoutJournal"]
