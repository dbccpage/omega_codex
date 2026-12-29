from __future__ import annotations

"""Caller-owned model turns, independent cases, and executable artifact loading."""
import json
import re
from dataclasses import replace
from pathlib import Path
from uuid import uuid4
import yaml
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnRequestV1
from omega_engine_woland.domain.providers.types import BudgetExceeded, ProviderConfigError
from omega_engine.moscow.operads.domain.autopoiesis.learning import (
    EvaluationCase,
    EvaluationObservation,
    FileChange,
    LearningBlocked,
    LearningCandidate,
    artifact_text_digest,
    canonical,
    digest,
)
from .git_learning import git_blob, safe_path
from .agent_learning_support import reply_json
from .agent_learning_support import compile_workflow_graph
from .agent_learning_support import call_parent
from .seat_learning_proposer import SeatLearningProposer
from .artifact_runtime import ArtifactRuntime
from .artifact_evaluation_suite import ArtifactEvaluationSuite
from .command_evaluation_suite import CommandEvaluationSuite
