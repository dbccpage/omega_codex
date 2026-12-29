from __future__ import annotations

"""Domain Ports & Protocols for Operad operations.

AuthorityEffect: None.
"""
import contextlib
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Protocol
from .evidence import DiagnosticObservation
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from .operad_repository_port import OperadRepositoryPort
from .file_lock_port import FileLockPort
from .ports_support import null_file_lock
