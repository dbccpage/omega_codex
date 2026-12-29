from __future__ import annotations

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


def build_learning_completion(
    repository: Path,
    *,
    executor=None,
    context: CallerContext | None = None,
    config_path: Path | None = None,
    store_root: Path | None = None,
) -> LearningCompletion:
    from .evidence_turn_executor import EvidenceTurnExecutor
    from .learning_completion import LearningCompletion

    config = json.loads(config_path.read_text(encoding="utf-8")) if config_path is not None else {}
    store = LearningStore(store_root or repository / "runs" / "autop_learning")
    from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical

    configuration_bytes = canonical(
        {
            "evaluations": config,
            "provider": context.provider if context else None,
            "model": context.model if context else None,
        }
    )
    configuration_reference = hashlib.sha256(configuration_bytes).hexdigest()
    preserved = store.vault.put_file(configuration_bytes, configuration_reference)
    if preserved.is_err:
        raise preserved.error
    if executor is not None:
        executor = EvidenceTurnExecutor(executor, store.vault)
    suites = []
    for spec in config.get("evaluations", []):
        if spec.get("mode", "artifact") == "command":
            suites.append(
                CommandEvaluationSuite(
                    spec["id"], spec["cases"], spec["allowed_paths"], spec["commands"]
                )
            )
        else:
            suites.append(
                ArtifactEvaluationSuite(spec["id"], spec["cases"], spec["allowed_paths"], executor)
            )
    service = LearningService(
        store,
        GitLearningWorkspace(repository, store.root / "workspaces"),
        proposer=SeatLearningProposer(executor, suites) if executor is not None else None,
        evaluations=suites,
        publisher=GitHubLearningPublisher(config["github_repository"])
        if config.get("github_repository")
        else None,
    )
    return LearningCompletion(repository, service, context, configuration_reference)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .learning_completion import LearningCompletion
