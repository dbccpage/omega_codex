from __future__ import annotations

import enum
import json
import sqlite3
from dataclasses import dataclass
from typing import Any, Iterator
import blake3

GENESIS_DIGEST = "0" * 64
LEDGER_SCHEMA_VERSION = "omega.oewas.receipt_ledger.v1"


def canonical_payload(value: Any) -> str:
    """A payload's canonical text.

    Sorted keys and no incidental whitespace, so two structurally equal receipts
    hash alike and the digest is a property of the content rather than of how it
    was serialised.
    """
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def entry_digest(sequence: int, prev_digest: str, payload: str) -> str:
    """`BLAKE3(sequence || prev_digest || payload)`.

    The sequence number is inside the digest so that reordering two entries --
    which leaves every payload and link byte-identical -- still breaks the chain.
    """
    hasher = blake3.blake3()
    hasher.update(LEDGER_SCHEMA_VERSION.encode("utf-8"))
    hasher.update(str(sequence).encode("utf-8"))
    hasher.update(b"\x00")
    hasher.update(prev_digest.encode("utf-8"))
    hasher.update(b"\x00")
    hasher.update(payload.encode("utf-8"))
    return hasher.hexdigest()
