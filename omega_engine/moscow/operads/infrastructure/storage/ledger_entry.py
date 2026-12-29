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


@dataclass(frozen=True, slots=True)
class LedgerEntry:
    """One receipt, and its position in the chain."""

    sequence: int
    payload: str
    prev_digest: str
    entry_digest: str
