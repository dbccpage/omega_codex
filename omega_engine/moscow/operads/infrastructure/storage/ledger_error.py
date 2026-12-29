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


class LedgerError(RuntimeError):
    """A refusal: the ledger will not do what was asked."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"LEDGER_ERROR[{code}]: {message}")
        self.code = code
        self.message = message
