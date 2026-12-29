from __future__ import annotations

import contextlib
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Protocol
from .evidence import DiagnosticObservation
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad


@contextlib.contextmanager
def null_file_lock(lock_path: Path, timeout_seconds: float = 30.0) -> Iterator[None]:
    """Null object implementation of FileLockPort (no-op context manager)."""
    yield
