"""SCALE-002 S5 — Soviet estate kills for panel-default automation stack.

Landau: state invariant → derive failure → kill with real mutation.
AuthorityEffect None. No GlobalGreen. Panel applied always false.
stage_5 skipped_on_demand. Human ACCEPT required for apply_allowed.
"""

from __future__ import annotations

import importlib
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.research.claim_queue import (
    ClaimQueueError,
    refuse_if_multi_requested,
)
from omega_engine_woland.use_cases.research.live_residual import (
    LiveResidualDriver,
    LiveResidualError,
    LiveResidualReceipt,
    refuse_apply_without_accept,
    require_estate_paper_path,
    run_fixture_live_residual_round,
)
from omega_engine_woland.use_cases.research.skill_panel_driver import (
    SkillPanelError,
    SkillPanelReceipt,
    run_fixture_improver_panel,
)
from omega_engine_woland.use_cases.research.stage5_on_demand import (
    ON_DEMAND_TOKEN,
    STATUS_SKIPPED_ON_DEMAND,
    Stage5OnDemandError,
    evaluate_stage5_on_demand,
    refuse_if_stage5_auto,
    skip_stage5_on_demand,
)

# ---------------------------------------------------------------------------
# Invariant: SCALE-002 modules remain importable
# ---------------------------------------------------------------------------

_SCALE_002_MODULES = (
    "omega_engine_woland.infrastructure.research.claim_queue",
    "omega_engine_woland.use_cases.research.skill_panel_driver",
    "omega_engine_woland.use_cases.research.live_residual",
    "omega_engine_woland.use_cases.research.stage5_on_demand",
    "omega_engine_woland.domain.research.authorization",
)


def test_scale_002_modules_importable():
    for name in _SCALE_002_MODULES:
        assert importlib.import_module(name) is not None


# ---------------------------------------------------------------------------
# Fixtures
# ---------------------------------------------------------------------------


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "fixture_paper"
    root.mkdir()
    (root / "000_demo.md").write_text("# Demo\n", encoding="utf-8")
    docs = root / "docs"
    docs.mkdir()
    (docs / "claim_queue.yaml").write_text(
        "residuals:\n  - id: R-001\n    priority: 10\n    status: open\n",
        encoding="utf-8",
    )
    return root


@pytest.fixture()
def estate_mirror(tmp_path: Path) -> Path:
    root = (
        tmp_path
        / "omega_engine"
        / "research"
        / "published"
        / "scale_002_s5"
        / "000_demo"
    )
    root.mkdir(parents=True)
    (root / "000_demo.md").write_text("# Scale-002 S5 demo\n", encoding="utf-8")
    docs = root / "docs"
    docs.mkdir()
    (docs / "scale_claim_queue.yaml").write_text(
        """schema_version: urn:omega:oears:scale_claim_queue:v1
authority_effect: None
residuals:
  - id: R-SCALE-002-S5
    priority: 5
    status: open
    note: soviet estate residual
  - id: R-LATER
    priority: 99
    status: open
""",
        encoding="utf-8",
    )
    return root


# ---------------------------------------------------------------------------
# Invariant: AuthorityEffect None / no GlobalGreen / no applied on panel
# ---------------------------------------------------------------------------


def test_soviet_panel_receipt_refuses_global_green():
    with pytest.raises(SkillPanelError, match="GlobalGreen"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id="stage_1_improver",
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            claims_global_green=True,
        )


def test_soviet_panel_receipt_refuses_applied():
    with pytest.raises(SkillPanelError, match="applied=True"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id="stage_1_improver",
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            applied=True,
        )


def test_soviet_panel_receipt_refuses_stage5_invoked():
    with pytest.raises(SkillPanelError, match="stage_5"):
        SkillPanelReceipt(
            receipt_id="r1",
            job_id="j1",
            stage_id="stage_1_improver",
            skill_id="paper-improver",
            spoe_id="rip-papers",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            stage_5_invoked=True,
        )


def test_soviet_live_receipt_refuses_applied_and_stage5():
    with pytest.raises(LiveResidualError, match="applied=True"):
        LiveResidualReceipt(
            receipt_id="r1",
            job_id="j1",
            paper_path="/x",
            residual_id="R",
            status="AUTHORIZED",
            human_accept_proven=True,
            apply_allowed=True,
            applied=True,
        )
    with pytest.raises(LiveResidualError, match="stage_5"):
        LiveResidualReceipt(
            receipt_id="r1",
            job_id="j1",
            paper_path="/x",
            residual_id="R",
            status="COMPLETED",
            stage_5_invoked=True,
        )


# ---------------------------------------------------------------------------
# Invariant: one-row claim queue; multi-row refused
# ---------------------------------------------------------------------------


def test_soviet_multi_row_claim_queue_refused():
    refuse_if_multi_requested(1)
    with pytest.raises(ClaimQueueError, match="one-row-per-round"):
        refuse_if_multi_requested(3)


# ---------------------------------------------------------------------------
# Invariant: estate pathspec only
# ---------------------------------------------------------------------------


def test_soviet_non_estate_path_refused(tmp_path: Path):
    outsider = tmp_path / "not_estate"
    outsider.mkdir()
    (outsider / "p.md").write_text("# x\n", encoding="utf-8")
    with pytest.raises(LiveResidualError, match="pathspec refuse"):
        require_estate_paper_path(outsider)


# ---------------------------------------------------------------------------
# Invariant: stage_5 skipped_on_demand; auto-invoke death
# ---------------------------------------------------------------------------


def test_soviet_stage5_default_skip():
    gate = skip_stage5_on_demand()
    assert gate.to_dict()["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert gate.invoked is False


def test_soviet_stage5_auto_invoke_killed():
    with pytest.raises(Stage5OnDemandError, match="auto-invoke"):
        evaluate_stage5_on_demand(allow_auto_invoke=True)
    with pytest.raises(Stage5OnDemandError, match="auto-invoke forbidden"):
        refuse_if_stage5_auto(stage_5_invoked=True)


def test_soviet_stage5_token_request_still_not_invoked():
    gate = evaluate_stage5_on_demand(
        request_stage_5=True, on_demand_token=ON_DEMAND_TOKEN
    )
    assert gate.invoked is False
    assert gate.status == "requested_on_demand"


# ---------------------------------------------------------------------------
# Invariant: human ACCEPT path; agent death; apply without ACCEPT death
# ---------------------------------------------------------------------------


def test_soviet_agent_accept_killed(estate_mirror: Path):
    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    with pytest.raises(LiveResidualError, match="authorization refused"):
        driver.issue_human_decision(live, operator_id="agent", decision="ACCEPT")


def test_soviet_apply_without_accept_killed(estate_mirror: Path):
    live = LiveResidualDriver(
        gateway=OearsLlmGateway.builtin()
    ).run_live_residual_round(estate_mirror)
    with pytest.raises(LiveResidualError, match="package apply refused"):
        refuse_apply_without_accept(live)


# ---------------------------------------------------------------------------
# End-to-end panel-default path (fixture gateway)
# ---------------------------------------------------------------------------


def test_soviet_e2e_panel_default_path(estate_mirror: Path, paper_pkg: Path):
    """One residual reaches the panel; legacy ACCEPT remains fenced."""
    # Panel on fixture paper
    panel = run_fixture_improver_panel(
        paper_pkg, gateway=OearsLlmGateway.builtin(), residual_id="R-001"
    )
    assert panel["status"] == "COMPLETED"
    assert panel["applied"] is False
    assert panel["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert panel["authority_effect"] == "None"

    # Live estate pathspec
    live_dict = run_fixture_live_residual_round(
        estate_mirror, gateway=OearsLlmGateway.builtin()
    )
    assert live_dict["estate_path_ok"] is True
    assert live_dict["residual_id"] == "R-SCALE-002-S5"
    assert live_dict["one_row_selected"] is True
    assert live_dict["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert live_dict["applied"] is False
    assert live_dict["human_accept_proven"] is False

    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    with pytest.raises(LiveResidualError, match="P3-07D"):
        driver.issue_human_decision(live, operator_id="ooutwire", decision="ACCEPT")


def test_soviet_e2e_reject_blocks_apply(estate_mirror: Path):
    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    rejected = driver.issue_human_decision(
        live, operator_id="ooutwire", decision="REJECT"
    )
    assert rejected.apply_allowed is False
    with pytest.raises(LiveResidualError, match="package apply refused"):
        refuse_apply_without_accept(rejected)
