"""SCALE-002 S1 — skill_panel_driver wired to improver stage.

AuthorityEffect: None. Fixture gateway. applied always false.
"""

from __future__ import annotations

import base64
import json
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.use_cases.research.skill_panel_driver import (
    BOUNDED_STAGE_ID,
    SkillPanelDriver,
    SkillPanelError,
    SkillPanelReceipt,
    run_fixture_improver_panel,
)


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "fixture_paper"
    root.mkdir()
    (root / "000_demo.md").write_text(
        "# Demo paper\n\nOpen residual R-001.\n", encoding="utf-8"
    )
    (root / "docs").mkdir()
    (root / "docs" / "claim_queue.yaml").write_text(
        "residuals:\n  - id: R-001\n    status: open\n",
        encoding="utf-8",
    )
    return root


def test_run_fixture_improver_panel_completed_not_applied(
    paper_pkg: Path, tmp_path: Path
):
    tape = tmp_path / "job_tape"
    receipt = run_fixture_improver_panel(
        paper_pkg,
        gateway=OearsLlmGateway.builtin(),
        residual_id="R-001",
        tape_dir=tape,
    )
    assert receipt["status"] == "COMPLETED"
    assert receipt["stage_id"] == BOUNDED_STAGE_ID
    assert receipt["skill_id"] == "paper-improver"
    assert receipt["applied"] is False
    assert receipt["human_apply_required"] is True
    assert receipt["stage_5_invoked"] is False
    assert receipt["authority_effect"] == "None"
    assert receipt["claims_global_green"] is False
    assert receipt["propose_receipt"]["stage_route"]["propose_model"] == (
        "deepseek/deepseek-v4-flash"
    )
    assert "R-001" in receipt["residual_open_ids"]
    assert "OEARS-SCALE-002-HUMAN-APPLY" in receipt["residual_open_ids"]
    # stage tape: STARTED + COMPLETED
    lines = (tape / "stages.ndjson").read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 2


def test_schema_invalid_propose_keeps_the_raw_reply_on_the_failed_tape(
    paper_pkg: Path, tmp_path: Path
):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway

    raw = b"not-json"
    gateway, provider = make_gateway(tmp_path, model="deepseek/deepseek-v4-flash", raw_content=raw.decode())

    tape = tmp_path / "job_tape"
    with pytest.raises(SkillPanelError, match="PFP_TASK_ENVELOPE"):
        run_fixture_improver_panel(paper_pkg, gateway=gateway, tape_dir=tape)
    assert len(provider.calls) == 1
    lines = (tape / "stages.ndjson").read_text(encoding="utf-8").strip().splitlines()
    assert len(lines) == 2
    failed = json.loads(lines[-1])
    assert failed["status"] == "FAILED"
    prefix = "panel propose failed: PfpTurnRefusal "
    assert failed["note"].startswith(prefix)
    payload = json.loads(failed["note"].removeprefix(prefix))
    assert payload["code"] == "PFP_TASK_ENVELOPE"
    assert base64.b64decode(payload["pfp"]["raw_reply_base64"]) == raw
    assert payload["budget_receipt"] is None


def test_missing_paper_path_refused(tmp_path: Path):
    with pytest.raises(SkillPanelError, match="does not exist"):
        run_fixture_improver_panel(tmp_path / "nope", gateway=OearsLlmGateway.builtin())


def test_non_improver_stage_refused(paper_pkg: Path):
    d = SkillPanelDriver(gateway=OearsLlmGateway.builtin())
    with pytest.raises(SkillPanelError, match="binds only"):
        d._require_improver_stage("stage_2_adversary")


def test_receipt_cannot_set_applied():
    with pytest.raises(SkillPanelError, match="applied=True"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id=BOUNDED_STAGE_ID,
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            applied=True,
        )


def test_receipt_cannot_claim_global_green():
    with pytest.raises(SkillPanelError, match="GlobalGreen"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id=BOUNDED_STAGE_ID,
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            claims_global_green=True,
        )


def test_receipt_cannot_invoke_stage_5():
    with pytest.raises(SkillPanelError, match="stage_5"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id=BOUNDED_STAGE_ID,
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            stage_5_invoked=True,
        )
