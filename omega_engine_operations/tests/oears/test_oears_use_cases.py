# -*- coding: utf-8 -*-
"""Unit tests for OEARS use cases."""
from pathlib import Path

from omega_engine_operations.use_cases.oears import (
    OearsCliRunnerUseCase,
    PanelRunnerUseCase,
)


def test_panel_runner_reports_the_bout_terminal_not_a_pass(tmp_path: Path):
    from omega_engine.moscow.woland.domain.estate_ports import ROUTING_TERMINAL_BY_BOUT_STATUS
    from omega_engine.moscow.woland.runtime import build_woland_swarm
    from omega_engine.moscow.woland.use_cases.base_swarm.specializations import (
        OmegaEnginePaperReviewSwarm,
    )

    woland = build_woland_swarm(OmegaEnginePaperReviewSwarm, repo_root=tmp_path)
    res = PanelRunnerUseCase(woland).execute("Review the panel paper.", "panel-test").unwrap()
    assert res["routing_terminal"] == ROUTING_TERMINAL_BY_BOUT_STATUS[res["bout_status"]]
    # A fixture bout never reaches CheckPassed, so the panel does not pass.
    assert res["status"] == "NOT_PASSED"
    assert res["fixture_mode"] is True


def test_panel_runner_refuses_a_swarm_of_another_specialisation(tmp_path: Path):
    import pytest

    from omega_engine.moscow.woland.domain.specialization import SpecializationError
    from omega_engine.moscow.woland.runtime import build_woland_swarm
    from omega_engine.moscow.woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
    from omega_engine.moscow.woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

    with pytest.raises(SpecializationError) as raised:
        PanelRunnerUseCase(
            build_woland_swarm(
                OmegaEngineWolandSwarm, specialization=RESEARCH_PROFILE_V01, repo_root=tmp_path
            )
        )
    assert raised.value.code == "SPECIALIZATION_MISMATCH"


def test_oears_cli_runner_use_case(tmp_path: Path):
    runner = OearsCliRunnerUseCase()
    target_path = tmp_path / "000_projection_obstruction.md"
    target_path.write_text("# Test Paper", encoding="utf-8")
    res = runner.execute(target_path, dev_only=True)
    assert res["status"] == "SUCCESS"
    assert res["stages_completed"] == 5
