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
from .learning_runtime_support import build_learning_completion


class EvidenceTurnExecutor:
    """Preserve actual requests and replies without creating another budget."""

    def __init__(self, executor, vault):
        self.executor, self.vault = (executor, vault)
        self.budget_controller = getattr(executor, "budget_controller", None)
        self.trace_refs: list[str] = []

    @property
    def cascade_models(self):
        return getattr(self.executor, "cascade_models", None)

    def __call__(self, request):
        from dataclasses import asdict
        from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical

        material = {"request": asdict(request), "origin": "autop"}
        failure = None
        material["request"]["context_bytes"] = request.context_bytes.hex()
        try:
            reply = self.executor(request)
            material["reply"] = asdict(reply)
            material["reply"]["raw_bytes"] = reply.raw_bytes.hex()
        except Exception as exc:
            failure = exc
            material["error"] = f"{type(exc).__name__}: {exc}"
            raise
        finally:
            raw = canonical(material)
            sha = hashlib.sha256(raw).hexdigest()
            stored = self.vault.put_file(raw, sha)
            if stored.is_err:
                if failure is not None:
                    failure.add_note(f"Evidence persistence failed: {stored.error}")
                else:
                    raise stored.error.with_partial(unpersisted_trace=material, trace_sha256=sha)
            else:
                self.trace_refs.append(sha)
        return reply
