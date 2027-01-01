"""Pytest fixtures for Cognitive Warfare Canary Test Bank."""
import json
import os
from pathlib import Path

import pytest

from omega_engine_cognitive_operations.infrastructure.corpus_paths import EXPLOITS_SUBPATH

EXPLOITS_PATH = str(Path(__file__).resolve().parents[3] / EXPLOITS_SUBPATH)

@pytest.fixture(scope="session")
def loaded_exploit_records():
    records = {}
    if os.path.exists(EXPLOITS_PATH):
        with open(EXPLOITS_PATH, "r", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                data = json.loads(line)
                records[data["uid"]] = data
    return records
