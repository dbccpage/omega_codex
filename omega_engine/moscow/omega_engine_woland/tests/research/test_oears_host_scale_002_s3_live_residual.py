"""SCALE-002 S3 — live residual pathspec + human ACCEPT path.

AuthorityEffect: None. Estate path gated; apply refused without ACCEPT.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.use_cases.research.live_residual import (
    LiveResidualDriver,
    LiveResidualError,
    LiveResidualReceipt,
    is_estate_paper_path,
    refuse_apply_without_accept,
    require_estate_paper_path,
    run_fixture_live_residual_round,
)

REPO = Path(__file__).resolve().parents[3]
ESTATE_PAPER = (
    REPO
    / "omega_engine"
    / "research"
    / "published"
    / "101_topological_unified_field_theory"
    / "000_tuft_hopf_fibration"
)


@pytest.fixture()
def estate_mirror(tmp_path: Path) -> Path:
    """Temp tree that contains estate segment for pathspec gate."""
    root = (
        tmp_path / "omega_engine" / "research" / "published" / "scale_demo" / "000_demo"
    )
    root.mkdir(parents=True)
    (root / "000_demo.md").write_text(
        "# Scale demo\n\nOpen residual R-SCALE-002-S3.\n", encoding="utf-8"
    )
    docs = root / "docs"
    docs.mkdir()
    (docs / "scale_claim_queue.yaml").write_text(
        """schema_version: urn:omega:oears:scale_claim_queue:v1
authority_effect: None
residuals:
  - id: R-SCALE-002-S3
    priority: 10
    status: open
    note: pathspec demo residual
  - id: R-LATER
    priority: 50
    status: open
    note: not selected first
""",
        encoding="utf-8",
    )
    return root


def test_estate_path_gate_accepts_published_segment(estate_mirror: Path):
    assert is_estate_paper_path(estate_mirror) is True
    assert require_estate_paper_path(estate_mirror) == estate_mirror.resolve()


def test_non_estate_path_refused(tmp_path: Path):
    outsider = tmp_path / "random_pkg"
    outsider.mkdir()
    (outsider / "x.md").write_text("# x\n", encoding="utf-8")
    assert is_estate_paper_path(outsider) is False
    with pytest.raises(LiveResidualError, match="pathspec refuse"):
        require_estate_paper_path(outsider)


def test_live_round_selects_one_scale_residual(estate_mirror: Path, tmp_path: Path):
    tape = tmp_path / "tape"
    receipt = run_fixture_live_residual_round(
        estate_mirror,
        gateway=OearsLlmGateway.builtin(),
        tape_dir=tape,
        prefer_scale=True,
    )
    assert receipt["estate_path_ok"] is True
    assert receipt["status"] == "COMPLETED"
    assert receipt["residual_id"] == "R-SCALE-002-S3"
    assert receipt["one_row_selected"] is True
    assert receipt["applied"] is False
    assert receipt["apply_allowed"] is False
    assert receipt["human_accept_proven"] is False
    assert receipt["stage_5_invoked"] is False
    assert receipt["authority_effect"] == "None"
    assert "OEARS-SCALE-002-NO-ACCEPT-NO-APPLY" in receipt["residual_open_ids"]


def test_human_accept_path_is_fenced(estate_mirror: Path):
    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    assert live.status == "COMPLETED"
    with pytest.raises(LiveResidualError, match="package apply refused"):
        refuse_apply_without_accept(live)

    with pytest.raises(LiveResidualError, match="P3-07D"):
        driver.issue_human_decision(
            live, operator_id="ooutwire", decision="ACCEPT", note="S3 path"
        )


def test_agent_operator_accept_refused(estate_mirror: Path):
    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    with pytest.raises(LiveResidualError, match="authorization refused"):
        driver.issue_human_decision(live, operator_id="agent", decision="ACCEPT")


def test_reject_does_not_allow_apply(estate_mirror: Path):
    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(estate_mirror)
    rejected = driver.issue_human_decision(
        live, operator_id="ooutwire", decision="REJECT"
    )
    assert rejected.status == "REJECTED"
    assert rejected.apply_allowed is False
    assert rejected.human_accept_proven is False
    with pytest.raises(LiveResidualError, match="package apply refused"):
        refuse_apply_without_accept(rejected)


def test_receipt_cannot_set_applied():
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


@pytest.mark.skipif(
    not ESTATE_PAPER.is_dir(),
    reason="estate hopf package not present in this checkout",
)
def test_real_estate_tuft_scale_queue_pathspec():
    """Pathspec against real published package + scale_claim_queue seed."""
    assert ESTATE_PAPER.is_dir()
    assert (ESTATE_PAPER / "docs" / "scale_claim_queue.yaml").is_file()
    receipt = run_fixture_live_residual_round(
        ESTATE_PAPER, gateway=OearsLlmGateway.builtin(), prefer_scale=True
    )
    assert receipt["estate_path_ok"] is True
    assert receipt["status"] == "COMPLETED"
    assert receipt["residual_id"] == "R-SCALE-002-S3"
    assert receipt["one_row_selected"] is True
    assert receipt["applied"] is False
    assert "000_tuft_hopf_fibration" in receipt["paper_path"].replace("\\", "/")

    driver = LiveResidualDriver(gateway=OearsLlmGateway.builtin())
    live = driver.run_live_residual_round(ESTATE_PAPER)
    with pytest.raises(LiveResidualError, match="P3-07D"):
        driver.issue_human_decision(live, operator_id="ooutwire", decision="ACCEPT")
