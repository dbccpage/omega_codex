from __future__ import annotations

"""Composition for explicit host imports and Woland completion notifications."""
import hashlib
import json
from dataclasses import replace
from datetime import datetime, timezone
from pathlib import Path
from omega_engine.moscow.operads.application.autopoiesis.learning import LearningService
from omega_engine.moscow.operads.domain.autopoiesis.learning import CallerContext, artifact_text_digest
from omega_engine.moscow.operads.infrastructure.autopoiesis.intake import capture_episode
from omega_engine.moscow.operads.infrastructure.skill_garden.transcript_harvester import (
    iter_skill_invocations,
)
from omega_engine.moscow.operads.infrastructure.skill_garden.usage_ledger import (
    append_usage_events,
    garden_roster,
    make_usage_event,
    normalize_skill_id,
)
from .agent_learning import (
    ArtifactEvaluationSuite,
    ArtifactRuntime,
    CommandEvaluationSuite,
    SeatLearningProposer,
)
from .git_learning import GitHubLearningPublisher, GitLearningWorkspace, command
from .learning_store import LearningStore
from .evidence_turn_executor import EvidenceTurnExecutor
from .learning_completion import LearningCompletion
from .learning_runtime_support import build_learning_completion
