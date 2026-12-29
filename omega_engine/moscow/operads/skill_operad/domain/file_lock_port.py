from __future__ import annotations

import contextlib
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Protocol
from .evidence import DiagnosticObservation
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from .ports_support import null_file_lock


class FileLockPort(Protocol):
    """Port for exclusive file locking."""

    def __call__(
        self, lock_path: Path, timeout_seconds: float = 30.0
    ) -> contextlib.AbstractContextManager[None]: ...
