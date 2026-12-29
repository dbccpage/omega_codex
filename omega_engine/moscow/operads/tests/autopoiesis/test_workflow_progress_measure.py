"""``ArtifactRuntime.workflow`` advances with a measure that matches the step.

AuthorityEffect: None. A workflow step that moves the run to another scene is progress;
it is not a dry round.
"""

from __future__ import annotations

from omega_engine.moscow.operads.domain.autopoiesis.learning import CallerContext
from omega_engine.moscow.operads.infrastructure.autopoiesis import artifact_runtime
from omega_engine.moscow.operads.infrastructure.autopoiesis.agent_learning import ArtifactRuntime
from omega_engine.moscow.operads.tests.autopoiesis.test_learning_artifacts import (  # noqa: F401
    Budget,
    FixtureExecutor,
    artifacts,
)


def test_a_scene_changing_step_passes_progressed_true_and_keeps_dry_rounds_zero(
    tmp_path,
    artifacts,
    monkeypatch,  # noqa: F811
):
    real = artifact_runtime.advance_bout
    seen = []

    def spy(scheduler, state, result, progress):
        advanced = real(scheduler, state, result, progress)
        seen.append((state.current_scene_id, progress.progressed, advanced.unwrap()))
        return advanced

    monkeypatch.setattr(artifact_runtime, "advance_bout", spy)
    budget = Budget()
    runtime = ArtifactRuntime(
        tmp_path,
        FixtureExecutor(budget),
        CallerContext("fixture", "fixture-model", "parent", budget),
    )
    runtime.run("WORKFLOW", artifacts["WORKFLOW"], "Validate this missing manifest")

    first_scene, first_progressed, first_state = seen[0]
    assert first_scene == "check"
    assert first_state.current_scene_id == "report"
    assert first_progressed is True
    assert first_state.dry_rounds == 0
    assert all(progressed for _, progressed, _ in seen)
    assert seen[-1][2].terminal_status == "COMPLETED"
    assert seen[-1][2].dry_rounds == 0
