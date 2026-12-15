"""SCALE-006 S2 — panel-default CODE rust propose + soviet host judge."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.use_cases.research.code_panel_driver import (
    BOUNDED_STAGE_ID,
    CodePanelError,
    CodePanelReceipt,
    run_fixture_code_rust_panel,
)


@pytest.fixture()
def code_target(tmp_path: Path) -> Path:
    root = tmp_path / "omega_engine" / "crates" / "demo"
    root.mkdir(parents=True)
    (root / "lib.rs").write_text("pub fn f() {}\n", encoding="utf-8")
    return root


def test_fixture_code_rust_panel(code_target: Path) -> None:
    rec = run_fixture_code_rust_panel(code_target, gateway=OearsLlmGateway.builtin())
    assert rec.status == "COMPLETED"
    assert rec.stage_id == BOUNDED_STAGE_ID
    assert rec.skill_id == "techne-code-rust-principal-developer"
    assert rec.applied is False
    assert rec.authority_effect == "None"
    assert rec.claims_global_green is False
    assert rec.stage_route is not None
    assert rec.stage_route["propose_model"] == "deepseek/deepseek-v4-flash"
    assert rec.stage_route["tier"] == "propose_cheap"
    assert rec.soviet_status == "HOST_JUDGE_RECORDED"
    assert "OEARS-SCALE-006-HUMAN-APPLY" in rec.residual_open_ids
    d = rec.to_dict()
    assert d["applied"] is False


def test_missing_target_refused(tmp_path: Path) -> None:
    with pytest.raises(CodePanelError, match="does not exist"):
        run_fixture_code_rust_panel(
            tmp_path / "nope", gateway=OearsLlmGateway.builtin()
        )


def test_receipt_forbids_applied() -> None:
    with pytest.raises(CodePanelError, match="applied"):
        CodePanelReceipt(
            receipt_id="r",
            target_path="/x",
            stage_id=BOUNDED_STAGE_ID,
            skill_id="techne-code-rust-principal-developer",
            status="COMPLETED",
            applied=True,
        )
