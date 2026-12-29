from __future__ import annotations
from omega_engine_operations.domain.rop.result import Result
from omega_engine.moscow.operads.domain.operad.operad_repository_error import OperadRepositoryError
import contextlib
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Protocol
from .evidence import DiagnosticObservation
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from .ports_support import null_file_lock


class OperadRepositoryPort(Protocol):
    """Port for operad repository persistence and loading."""

    root_dir: Path

    def load_operad(self) -> Result[ColouredOperad, OperadRepositoryError]: ...

    def load_composition_matrix(self) -> Result[Dict[str, Any], OperadRepositoryError]: ...

    def load_agent_capability_slices(self) -> Result[Dict[str, Any], OperadRepositoryError]: ...

    def load_evidence_traces(
        self,
    ) -> Result[List[DiagnosticObservation], OperadRepositoryError]: ...

    def save_operad_signatures(
        self, operad: ColouredOperad
    ) -> Result[None, OperadRepositoryError]: ...
