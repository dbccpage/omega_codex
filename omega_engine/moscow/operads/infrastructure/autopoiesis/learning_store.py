from __future__ import annotations

"""CAS evidence and a durable, serial learning queue."""
import json
import sqlite3
from contextlib import contextmanager
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterator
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
from .learning_session import LearningSession
from .learning_store_learning_store import LearningStore
