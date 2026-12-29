"""Terminal persistence triggers learning without changing Woland verdicts."""

from __future__ import annotations

from pathlib import Path

from omega_engine.moscow.operads.infrastructure.autopoiesis.git_learning import command
from omega_engine.moscow.operads.infrastructure.autopoiesis.learning_runtime import (
    build_learning_completion,
)
from omega_engine_operations.infrastructure.intelligence_digestion import (
    DurableIntelligenceCollector,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.runtime import notify_persisted_learning
from omega_engine_woland.use_cases.skill_run_persistence import persist_skill_run


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def init_repo(root: Path) -> None:
    command(root, "git", "init", "-b", "main")
    command(root, "git", "config", "user.email", "test@example.invalid")
    command(root, "git", "config", "user.name", "Test")
    (root / "README").write_text("test", encoding="utf-8")
    command(root, "git", "add", "README")
    command(root, "git", "commit", "-m", "base")


def test_persisted_refusal_import_is_captured(tmp_path):
    init_repo(tmp_path)
    result = persist_skill_run(
        tmp_path / "_intelligence/_woland",
        task_key="refused_source",
        objective="Check the source",
        verdict="REFUSE",
        source="woland_skill",
        novella_md="Source missing; user correction: require a manifest.",
        created_utc="2026-10-02T00:00:00+00:00",
        dda_steps=[],
        summary={"corrections": ["Require a manifest before PASS."]},
        native_support=DefaultNativeOperationPort(),
    )
    assert result.is_ok
    notify_persisted_learning(tmp_path, result.unwrap(), "REFUSE", source="woland_skill")
    completion = build_learning_completion(tmp_path)
    jobs = completion.service.store.pending()
    assert len(jobs) == 1
    assert jobs[0]["episode"]["terminal_outcome"] == "REFUSE"
    assert jobs[0]["episode"]["corrections"] == ["Require a manifest before PASS."]
    assert len(DurableIntelligenceCollector(tmp_path).pending_work()) == 1
