from __future__ import annotations

"""Execution composition root with an explicitly unavailable default evaluator."""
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
from .runtime_support import find_repo_root
from .runtime_support import compute_file_sha256
from .file_artifact_custody import FileArtifactCustody
from .null_morphism_evaluator import NullMorphismEvaluator
from .runtime_support import build_meta_operad_engine
