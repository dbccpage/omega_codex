from __future__ import annotations

import hashlib
from datetime import datetime, timezone
from pathlib import Path
from typing import Sequence
from omega_engine.moscow.operads.application.ddc_execution.meta_operad_engine import (
    MetaOperadEngineUseCase,
)
from omega_engine.moscow.operads.domain.ddc_execution.errors import OperadDomainError, Refusal
from omega_engine.moscow.operads.domain.ddc_execution.execution import EvaluationOutcome
from omega_engine_operations.domain.rop.result import Err, Result
from .registry import FileOperadRegistry
from .trace_storage import FileTraceStorage


def find_repo_root(start: Path | None = None) -> Path:
    initial = (start or Path.cwd()).resolve()
    for candidate in (initial, *initial.parents):
        if (candidate / ".git").exists() and (candidate / "omega_engine_operads").is_dir():
            return candidate
    raise Refusal("OPERAD_ROOT_UNAVAILABLE", f"No repository marker above {initial}")


def compute_file_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        while chunk := handle.read(65536):
            digest.update(chunk)
    return digest.hexdigest()


def build_meta_operad_engine(repo_root: Path | None = None) -> MetaOperadEngineUseCase:
    from .file_artifact_custody import FileArtifactCustody
    from .null_morphism_evaluator import NullMorphismEvaluator
    from .file_input_snapshots import FileInputSnapshots

    root = repo_root or find_repo_root()
    return MetaOperadEngineUseCase(
        registry=FileOperadRegistry(root),
        traces=FileTraceStorage(root),
        evaluator=NullMorphismEvaluator(),
        artifacts=FileArtifactCustody(root),
        inputs=FileInputSnapshots(root),
        clock=lambda: datetime.now(timezone.utc).isoformat(),
    )
