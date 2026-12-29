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


class LearningSession(LearningSessionPort):
    """Learning operations bound to one store transaction."""

    def __init__(self, store: LearningStore, db: sqlite3.Connection) -> None:
        self.store = store
        self.db = db

    def lookup_lesson(self, lesson_id: str) -> Result[ReviewedLesson | None, AutopoiesisError]:
        try:
            row = self.db.execute(
                "SELECT outcome, url, candidate FROM lessons WHERE id=?", (lesson_id,)
            ).fetchone()
            return Ok(ReviewedLesson(*row) if row else None)
        except sqlite3.Error as error:
            return Err(AutopoiesisError("LEARNING_LESSON_READ_FAILED", str(error)))

    def record_lesson(
        self, lesson_id: str, candidate_id: str, outcome: str, url: str | None = None
    ) -> Result[None, AutopoiesisError]:
        try:
            self.db.execute(
                "INSERT OR REPLACE INTO lessons VALUES (?, ?, ?, ?)",
                (lesson_id, candidate_id, outcome, url),
            )
            return Ok(None)
        except sqlite3.Error as error:
            return Err(
                AutopoiesisError(
                    "LEARNING_LESSON_WRITE_FAILED",
                    str(error),
                    partial={"lesson_id": lesson_id, "candidate_id": candidate_id, "url": url},
                )
            )

    def finish(self, job_id: str, receipt: dict) -> Result[dict, AutopoiesisError]:
        return self.store.finish(self.db, job_id, receipt)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .learning_store_learning_store import LearningStore
