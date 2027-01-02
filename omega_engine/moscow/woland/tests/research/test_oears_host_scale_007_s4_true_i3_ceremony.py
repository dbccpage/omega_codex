"""SCALE-007 S4 — True-I3: agent refuse + funded human ceremony path."""

from __future__ import annotations

import pytest

from omega_engine_woland.entrypoints.research.true_i3_board import (
    FUNDED_CLOSE_CHECKLIST,
    HUMAN_CLOSE_TOKEN,
    TrueI3BoardError,
    board_snapshot,
    human_close_board,
    refuse_agent_board_close,
    residual_ledger_row,
)


def test_default_board_open() -> None:
    snap = board_snapshot()
    assert snap.status == "OPEN"
    assert snap.claims_global_green is False
    assert snap.authority_effect == "None"
    assert snap.process_pass_is_board_close is False


def test_agent_close_always_refused() -> None:
    with pytest.raises(TrueI3BoardError, match="refused"):
        refuse_agent_board_close(closer_id="agent", evidence_refs=["e1"])


def test_human_close_requires_token_and_checklist() -> None:
    with pytest.raises(TrueI3BoardError, match="token"):
        human_close_board(
            operator_id="jeremy-human",
            evidence_refs=["ev1"],
            checklist_satisfied=list(FUNDED_CLOSE_CHECKLIST),
            explicit_close_token="WRONG",
        )
    with pytest.raises(TrueI3BoardError, match="checklist"):
        human_close_board(
            operator_id="jeremy-human",
            evidence_refs=["ev1"],
            checklist_satisfied=["operator_id_non_agent"],
            explicit_close_token=HUMAN_CLOSE_TOKEN,
        )


def test_human_close_refuses_agent_operator() -> None:
    with pytest.raises(TrueI3BoardError, match="agent/sentinel"):
        human_close_board(
            operator_id="agent",
            evidence_refs=["ev1"],
            checklist_satisfied=list(FUNDED_CLOSE_CHECKLIST),
            explicit_close_token=HUMAN_CLOSE_TOKEN,
        )


def test_funded_human_ceremony_closes() -> None:
    rec = human_close_board(
        operator_id="human-operator-1",
        evidence_refs=["sha:abc", "host:green"],
        checklist_satisfied=list(FUNDED_CLOSE_CHECKLIST),
        explicit_close_token=HUMAN_CLOSE_TOKEN,
    )
    assert rec.status == "CLOSED_BY_HUMAN"
    assert rec.claims_global_green is False
    assert rec.authority_effect == "None"
    # default snapshot remains OPEN for agent path
    assert board_snapshot().status == "OPEN"


def test_residual_ledger_open() -> None:
    row = residual_ledger_row()
    assert row["status"] == "OPEN"
    assert row["authority_effect"] == "None"
