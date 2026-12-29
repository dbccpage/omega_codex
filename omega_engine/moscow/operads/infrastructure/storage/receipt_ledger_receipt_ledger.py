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


class ReceiptLedger:
    """An append-only, chained receipt ledger over SQLite.

    Opened on a path or `:memory:`. WAL and `synchronous=FULL` match the
    settings `SqliteUnitOfWork` uses, so a ledger sharing a database with it
    behaves the same way under a crash.
    """

    def __init__(self, db_path: str = ":memory:") -> None:
        self._db_path = db_path
        self._conn = sqlite3.connect(db_path)
        self._conn.row_factory = sqlite3.Row
        self._init_db()

    def close(self) -> None:
        self._conn.close()

    def __enter__(self) -> "ReceiptLedger":
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> None:
        self.close()

    def _init_db(self) -> None:
        if self._db_path != ":memory:":
            self._conn.execute("PRAGMA journal_mode=WAL;")
            self._conn.execute("PRAGMA synchronous=FULL;")
        self._conn.execute("PRAGMA busy_timeout=30000;")
        with self._conn:
            self._conn.execute(
                "\n                CREATE TABLE IF NOT EXISTS receipt_ledger_v1 (\n                    sequence     INTEGER PRIMARY KEY,\n                    payload      TEXT NOT NULL,\n                    prev_digest  TEXT NOT NULL,\n                    entry_digest TEXT NOT NULL UNIQUE\n                );\n                "
            )
            self._conn.execute(
                "\n                CREATE TRIGGER IF NOT EXISTS receipt_ledger_v1_no_update\n                BEFORE UPDATE ON receipt_ledger_v1\n                BEGIN\n                    SELECT RAISE(ABORT, 'receipt ledger is append-only');\n                END;\n                "
            )
            self._conn.execute(
                "\n                CREATE TRIGGER IF NOT EXISTS receipt_ledger_v1_no_delete\n                BEFORE DELETE ON receipt_ledger_v1\n                BEGIN\n                    SELECT RAISE(ABORT, 'receipt ledger is append-only');\n                END;\n                "
            )

    def __len__(self) -> int:
        row = self._conn.execute("SELECT COUNT(*) AS n FROM receipt_ledger_v1").fetchone()
        return int(row["n"])

    def entries(self) -> Iterator[LedgerEntry]:
        """Every entry, in sequence order."""
        from .ledger_entry import LedgerEntry

        for row in self._conn.execute(
            "SELECT sequence, payload, prev_digest, entry_digest FROM receipt_ledger_v1 ORDER BY sequence"
        ):
            yield LedgerEntry(
                sequence=int(row["sequence"]),
                payload=row["payload"],
                prev_digest=row["prev_digest"],
                entry_digest=row["entry_digest"],
            )

    def tip(self) -> str:
        """The head digest, or `GENESIS_DIGEST` when empty.

        Pin this somewhere the ledger does not control. It is the only way to
        detect that entries were removed from the end -- the chain itself cannot.
        """
        row = self._conn.execute(
            "SELECT entry_digest FROM receipt_ledger_v1 ORDER BY sequence DESC LIMIT 1"
        ).fetchone()
        return GENESIS_DIGEST if row is None else row["entry_digest"]

    def append(self, payload: Any) -> LedgerEntry:
        """Append one receipt and return the entry written."""
        from .ledger_entry import LedgerEntry
        from .ledger_error import LedgerError

        text = canonical_payload(payload)
        sequence = len(self) + 1
        prev = self.tip()
        digest = entry_digest(sequence, prev, text)
        try:
            with self._conn:
                self._conn.execute(
                    "INSERT INTO receipt_ledger_v1 (sequence, payload, prev_digest, entry_digest) VALUES (?, ?, ?, ?)",
                    (sequence, text, prev, digest),
                )
        except sqlite3.IntegrityError as error:
            raise LedgerError("DUPLICATE_ENTRY", str(error)) from error
        return LedgerEntry(sequence=sequence, payload=text, prev_digest=prev, entry_digest=digest)

    def verify(self) -> ChainVerdict:
        """Check every entry against its own digest and its predecessor's.

        Detects an altered payload, a broken link, a reordering, and a gap in the
        sequence. Does **not** detect entries removed from the end: see the
        module docstring and [`tip`].
        """
        from .chain_status import ChainStatus
        from .chain_verdict import ChainVerdict

        total = len(self)
        if total == 0:
            return ChainVerdict(
                status=ChainStatus.EMPTY,
                checked=0,
                total=0,
                detail="the ledger holds no entries; an empty chain is not an intact one",
            )
        expected_prev = GENESIS_DIGEST
        expected_sequence = 1
        checked = 0
        for entry in self.entries():
            if entry.sequence != expected_sequence:
                return ChainVerdict(
                    status=ChainStatus.TAMPERED,
                    checked=checked,
                    total=total,
                    detail=f"sequence gap: expected {expected_sequence}, found {entry.sequence}",
                )
            if entry.prev_digest != expected_prev:
                return ChainVerdict(
                    status=ChainStatus.TAMPERED,
                    checked=checked,
                    total=total,
                    detail=f"broken link at entry {entry.sequence}: prev_digest {entry.prev_digest[:16]}... does not match the previous entry's digest {expected_prev[:16]}...",
                )
            recomputed = entry_digest(entry.sequence, entry.prev_digest, entry.payload)
            if recomputed != entry.entry_digest:
                return ChainVerdict(
                    status=ChainStatus.TAMPERED,
                    checked=checked,
                    total=total,
                    detail=f"payload altered at entry {entry.sequence}: recomputed {recomputed[:16]}... but the row records {entry.entry_digest[:16]}...",
                )
            expected_prev = entry.entry_digest
            expected_sequence += 1
            checked += 1
        return ChainVerdict(
            status=ChainStatus.INTACT,
            checked=checked,
            total=total,
            detail=f"all {checked} entries chain from genesis; internal consistency only -- a removed tail cannot be detected without an external anchor on tip()",
        )

    def complete_against(self, pinned_tip: str) -> ChainCompletion:
        """Judge completeness against a tip pinned outside this database.

        Does not change [`verify`]. A deleted tail still verifies as `INTACT`
        and is incomplete against the earlier pin. Passing `tip()` read at
        check time reports the prefix that remains, not the pin that was lost.
        """
        from .chain_completion import ChainCompletion
        from .ledger_error import LedgerError

        if type(pinned_tip) is not str or pinned_tip == "":
            raise LedgerError("BAD_TIP", "an external tip pin must be a non-empty string")
        return ChainCompletion(
            verdict=self.verify(), pinned_tip=pinned_tip, observed_tip=self.tip()
        )

    def integrity_check(self) -> str:
        """SQLite's own `PRAGMA integrity_check`.

        Answers a different question from [`verify`]: whether the *database file*
        is structurally sound, not whether the *chain* is consistent. A corrupt
        page and an edited payload are different failures and are reported apart.
        """
        row = self._conn.execute("PRAGMA integrity_check;").fetchone()
        return str(row[0])


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .chain_completion import ChainCompletion
    from .chain_verdict import ChainVerdict
    from .ledger_entry import LedgerEntry
