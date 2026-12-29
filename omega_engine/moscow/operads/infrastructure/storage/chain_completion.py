from __future__ import annotations

import enum
import json
import sqlite3
from dataclasses import dataclass
from typing import Any, Iterator
import blake3
from .receipt_ledger_support import (
    GENESIS_DIGEST,
    LEDGER_SCHEMA_VERSION,
    canonical_payload,
    entry_digest,
)
from .chain_verdict import ChainVerdict


@dataclass(frozen=True, slots=True)
class ChainCompletion:
    """Whether an externally pinned tip still matches this ledger.

    `verify` can be `INTACT` on a truncated prefix. Completeness is that
    verdict plus equality with a tip the caller stored outside the database.
    """

    verdict: ChainVerdict
    pinned_tip: str
    observed_tip: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, ChainCompletion)
        return (
            self.verdict == other.verdict
            and self.pinned_tip == other.pinned_tip
            and (self.observed_tip == other.observed_tip)
        )

    def __hash__(self) -> int:
        return hash((type(self), self.verdict, self.pinned_tip, self.observed_tip))

    @property
    def is_complete(self) -> bool:
        from .chain_status import ChainStatus

        return self.verdict.status is ChainStatus.INTACT and self.observed_tip == self.pinned_tip
