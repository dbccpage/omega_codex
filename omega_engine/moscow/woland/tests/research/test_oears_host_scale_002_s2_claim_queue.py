"""SCALE-002 S2 — claim-queue one-row operator.

AuthorityEffect: None. One open residual per round; multi-row refused.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.research.claim_queue import (
    ClaimQueueError,
    load_claim_queue,
    refuse_if_multi_requested,
    resolve_claim_queue_path,
    select_one_open_from_paper,
)
from omega_engine_woland.use_cases.research.skill_panel_driver import (
    SkillPanelDriver,
    SkillPanelError,
    run_fixture_improver_panel_from_claim_queue,
)


def _write_queue(root: Path, body: str) -> Path:
    docs = root / "docs"
    docs.mkdir(parents=True, exist_ok=True)
    path = docs / "claim_queue.yaml"
    path.write_text(body, encoding="utf-8")
    return path


@pytest.fixture()
def paper_multi(tmp_path: Path) -> Path:
    root = tmp_path / "paper_multi"
    root.mkdir()
    (root / "000_demo.md").write_text("# Demo\n", encoding="utf-8")
    _write_queue(
        root,
        """schema_version: urn:omega:oears:claim_queue:v1
authority_effect: None
residuals:
  - id: R-HIGH
    priority: 10
    status: open
    note: first
  - id: R-LOW
    priority: 50
    status: open
    note: later
  - id: R-DONE
    priority: 1
    status: closed
    note: already done
""",
    )
    return root


@pytest.fixture()
def paper_queue_key(tmp_path: Path) -> Path:
    """Estate-style queue: key (TUFT)."""
    root = tmp_path / "paper_queue_key"
    root.mkdir()
    (root / "000_demo.md").write_text("# Demo\n", encoding="utf-8")
    _write_queue(
        root,
        """schema_version: urn:omega:tuft_claim_queue:v1.0.0
authority_effect: None
queue:
  - id: Q-OPEN
    priority: 5
    status: open
    title: open residual
  - id: Q-CLOSED
    priority: 1
    status: closed
    title: closed
""",
    )
    return root


def test_select_one_priority_asc(paper_multi: Path):
    queue, selected = select_one_open_from_paper(paper_multi)
    assert selected is not None
    assert selected.id == "R-HIGH"
    assert selected.priority == 10
    assert len(queue.open_rows()) == 2
    receipt = queue.to_receipt(selected)
    assert receipt["one_row_per_round"] is True
    assert receipt["selected"]["id"] == "R-HIGH"
    assert receipt["open_count"] == 2
    assert receipt["authority_effect"] == "None"
    assert receipt["claims_global_green"] is False


def test_select_one_empty_returns_none(tmp_path: Path):
    root = tmp_path / "empty"
    root.mkdir()
    _write_queue(
        root,
        "residuals:\n  - id: X\n    status: closed\n",
    )
    queue, selected = select_one_open_from_paper(root)
    assert selected is None
    assert queue.open_rows() == []


def test_refuse_multi_row_request():
    refuse_if_multi_requested(1)
    refuse_if_multi_requested(0)
    with pytest.raises(ClaimQueueError, match="one-row-per-round"):
        refuse_if_multi_requested(2)


def test_missing_claim_queue_raises(tmp_path: Path):
    root = tmp_path / "no_q"
    root.mkdir()
    with pytest.raises(ClaimQueueError, match="no claim_queue"):
        resolve_claim_queue_path(root)


def test_estate_queue_key(paper_queue_key: Path):
    queue, selected = select_one_open_from_paper(paper_queue_key)
    assert selected is not None
    assert selected in queue.rows
    assert selected.id == "Q-OPEN"
    assert selected.note == "open residual"


def test_panel_from_claim_queue_selects_one(paper_multi: Path, tmp_path: Path):
    tape = tmp_path / "tape"
    receipt = run_fixture_improver_panel_from_claim_queue(
        paper_multi, gateway=OearsLlmGateway.builtin(), tape_dir=tape
    )
    assert receipt["status"] == "COMPLETED"
    assert receipt["residual_id"] == "R-HIGH"
    assert receipt["one_row_selected"] is True
    assert receipt["applied"] is False
    assert receipt["human_apply_required"] is True
    assert receipt["stage_5_invoked"] is False
    assert receipt["claim_queue_receipt"]["selected"]["id"] == "R-HIGH"
    assert receipt["claim_queue_receipt"]["one_row_per_round"] is True
    assert "R-HIGH" in receipt["note"]


def test_panel_empty_queue_refused(tmp_path: Path):
    root = tmp_path / "empty_paper"
    root.mkdir()
    (root / "p.md").write_text("# x\n", encoding="utf-8")
    _write_queue(root, "residuals: []\n")
    receipt = run_fixture_improver_panel_from_claim_queue(
        root, gateway=OearsLlmGateway.builtin()
    )
    assert receipt["status"] == "REFUSED"
    assert receipt["one_row_selected"] is False
    assert receipt["claim_queue_receipt"]["open_count"] == 0
    assert receipt["applied"] is False


def test_panel_missing_queue_raises(tmp_path: Path):
    root = tmp_path / "no_q_paper"
    root.mkdir()
    (root / "p.md").write_text("# x\n", encoding="utf-8")
    with pytest.raises(SkillPanelError, match="claim queue"):
        SkillPanelDriver(
            gateway=OearsLlmGateway.builtin()
        ).run_improver_panel_from_claim_queue(root)


def test_load_bad_priority(tmp_path: Path):
    p = _write_queue(
        tmp_path,
        "residuals:\n  - id: Z\n    priority: not-a-number\n",
    )
    with pytest.raises(ClaimQueueError, match="bad priority"):
        load_claim_queue(p)
