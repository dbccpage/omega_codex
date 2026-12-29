from __future__ import annotations

import json
import sqlite3
from contextlib import contextmanager
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterator
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    LEARNER_VERSION,
    LearningBlocked,
    LearningEpisodeV1,
    LearningSessionPort,
    ReviewedLesson,
    canonical,
    digest,
)
from .file_harvest_vault import FileHarvestVault


class LearningStore:
    def __init__(self, root: Path):
        self.root = root
        self.root.mkdir(parents=True, exist_ok=True)
        self.vault = FileHarvestVault(root / "evidence")
        self.database = root / "queue.sqlite3"
        self.worker_database = root / "worker.sqlite3"
        with self.connect() as db:
            db.executescript(
                "\n                CREATE TABLE IF NOT EXISTS jobs (\n                    id TEXT PRIMARY KEY, episode TEXT NOT NULL,\n                    status TEXT NOT NULL DEFAULT 'QUEUED', receipt TEXT);\n                CREATE TABLE IF NOT EXISTS lessons (\n                    id TEXT PRIMARY KEY, candidate TEXT NOT NULL,\n                    outcome TEXT NOT NULL, url TEXT);\n                CREATE TABLE IF NOT EXISTS observations (\n                    id TEXT PRIMARY KEY, payload TEXT NOT NULL);\n            "
            )

    def connect(self) -> sqlite3.Connection:
        return sqlite3.connect(self.database, timeout=60)

    def enqueue(self, episode: LearningEpisodeV1) -> Result[str, AutopoiesisError]:
        job_id = digest([sorted({s.sha256 for s in episode.sources}), LEARNER_VERSION])
        try:
            with self.connect() as db:
                db.execute(
                    "INSERT OR IGNORE INTO jobs(id, episode) VALUES (?, ?)",
                    (job_id, canonical(asdict(episode)).decode()),
                )
            return Ok(job_id)
        except (sqlite3.Error, OSError) as error:
            return Err(
                AutopoiesisError("LEARNING_QUEUE_FAILED", str(error), partial={"job_id": job_id})
            )

    def run_serial(self, job_id, action, *, retry=False) -> Result[dict, AutopoiesisError]:
        result = None
        try:
            with self.serial(job_id, retry=retry) as (session, previous):
                result = action(session, previous)
            return result
        except LearningBlocked as error:
            return Err(
                AutopoiesisError(
                    error.message.split(":", 1)[0],
                    error.message,
                    blocked=True,
                    partial={"job_id": job_id},
                )
            )
        except AutopoiesisError as error:
            return Err(error.with_partial(job_id=job_id))
        except (sqlite3.Error, OSError, json.JSONDecodeError) as error:
            partial = {"job_id": job_id, "transaction_committed": False}
            if result is not None:
                partial.update({"receipt": result.value} if result.is_ok else result.error.partial)
            return Err(AutopoiesisError("LEARNING_TRANSACTION_FAILED", str(error), partial=partial))

    @contextmanager
    def serial(
        self, job_id: str, *, retry: bool = False
    ) -> Iterator[tuple[LearningSessionPort, dict | None]]:
        from .learning_session import LearningSession

        worker = sqlite3.connect(self.worker_database, timeout=60)
        active_error = None
        try:
            try:
                worker.execute("BEGIN IMMEDIATE")
            except sqlite3.OperationalError as exc:
                raise LearningBlocked("QUEUE_BUSY_EPISODE_RETAINED") from exc
            with self.connect() as db:
                row = db.execute(
                    "SELECT status, receipt FROM jobs WHERE id=?", (job_id,)
                ).fetchone()
                previous = json.loads(row[1]) if row and row[1] else None
                if previous is not None and (
                    type(previous) is not dict
                    or previous.get("overall_status") != row[0]
                    or row[0] not in {"NO_CHANGE", "BLOCKED", "FAILED", "VALIDATED"}
                    or previous.get("job_id") != job_id
                ):
                    raise AutopoiesisError(
                        "LEARNING_RECEIPT_INVALID", "Stored receipt does not match its job"
                    )
                if previous and (not (retry and row[0] in {"BLOCKED", "FAILED"})):
                    yield (LearningSession(self, db), previous)
                    return
                yield (LearningSession(self, db), None)
        except BaseException as error:
            active_error = error
            raise
        finally:
            try:
                try:
                    worker.rollback()
                finally:
                    worker.close()
            except sqlite3.Error as error:
                if active_error is None:
                    raise
                active_error.add_note(f"Worker lock cleanup failed: {error}")

    def finish(
        self, db: sqlite3.Connection, job_id: str, receipt: dict
    ) -> Result[dict, AutopoiesisError]:
        receipt = {
            "schema": "omega.autop.receipt.v2",
            "learner_version": LEARNER_VERSION,
            "job_id": job_id,
            "authority_effect": "None",
            "created_at": datetime.now(timezone.utc).isoformat(),
            **receipt,
        }
        receipt_id = digest(receipt)
        receipt["receipt_id"] = receipt_id
        destination = self.root / "receipts" / f"{receipt_id}.json"
        try:
            destination.parent.mkdir(exist_ok=True)
            self.vault._immutable_write(destination, canonical(receipt))
            db.execute(
                "UPDATE jobs SET status=?, receipt=? WHERE id=?",
                (receipt["overall_status"], canonical(receipt).decode(), job_id),
            )
            return Ok(receipt)
        except AutopoiesisError as error:
            return Err(
                error.with_partial(
                    receipt=receipt, receipt_path=str(destination), persistence="UNKNOWN"
                )
            )
        except (sqlite3.Error, OSError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_RECEIPT_FAILED",
                    str(error),
                    partial={
                        "receipt": receipt,
                        "receipt_path": str(destination),
                        "persistence": "UNKNOWN",
                    },
                )
            )

    def finish_receipt(self, job_id: str, receipt: dict) -> Result[dict, AutopoiesisError]:
        result = None
        try:
            with self.connect() as db:
                result = self.finish(db, job_id, receipt)
            return result
        except (sqlite3.Error, OSError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_TRANSACTION_FAILED",
                    str(error),
                    partial={
                        "receipt": result.value if result is not None and result.is_ok else receipt,
                        "transaction_committed": False,
                    },
                )
            )

    def observe(self, payload: dict) -> Result[None, AutopoiesisError]:
        try:
            with self.connect() as db:
                db.execute(
                    "INSERT OR IGNORE INTO observations VALUES (?, ?)",
                    (digest(payload), canonical(payload).decode()),
                )
            return Ok(None)
        except (sqlite3.Error, OSError) as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_OBSERVATION_FAILED",
                    str(error),
                    partial={"observation": payload, "persistence": "UNKNOWN"},
                )
            )

    def pending(self) -> Result[list[dict], AutopoiesisError]:
        try:
            with self.connect() as db:
                return Ok(
                    [
                        {"job_id": row[0], "status": row[1], "episode": json.loads(row[2])}
                        for row in db.execute(
                            "SELECT id, status, episode FROM jobs WHERE status IN ('QUEUED','BLOCKED','FAILED') ORDER BY rowid"
                        )
                    ]
                )
        except (sqlite3.Error, OSError, json.JSONDecodeError) as error:
            return Err(AutopoiesisError("LEARNING_QUEUE_READ_FAILED", str(error)))
