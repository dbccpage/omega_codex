"""True-I3 board residual - OPEN freeze; agent close refused."""

from __future__ import annotations

import pytest

from omega_engine_woland.entrypoints.research.true_i3_board import (
    RESIDUAL_CODE,
    RESIDUAL_ID,
    TrueI3BoardError,
    TrueI3BoardSnapshot,
    board_snapshot,
    refuse_agent_board_close,
    residual_ledger_row,
)


def test_board_snapshot_open():
    s = board_snapshot()
    d = s.to_dict()
    assert d["status"] == "OPEN"
    assert d["residual_id"] == RESIDUAL_ID
    assert d["residual_code"] == RESIDUAL_CODE
    assert d["ma_s5_process_path"] == "DONE"
    assert d["process_pass_is_board_close"] is False
    assert d["claims_global_green"] is False
    assert d["authority_effect"] == "None"
    assert "agent_cannot_close_True_I3_board" in d["nonclaims"]
    assert "explicit_human_close_authorization" in d["funded_close_checklist"]


def test_agent_close_always_refused():
    with pytest.raises(TrueI3BoardError, match=RESIDUAL_CODE):
        refuse_agent_board_close(closer_id="agent", evidence_refs=["x.md"])
    with pytest.raises(TrueI3BoardError, match=RESIDUAL_CODE):
        refuse_agent_board_close(closer_id="ooutwire", evidence_refs=["a", "b"])
    with pytest.raises(TrueI3BoardError, match="GlobalGreen"):
        refuse_agent_board_close(closer_id="human", claim_global_green=True)


def test_snapshot_cannot_be_closed_in_constructor():
    with pytest.raises(TrueI3BoardError, match="OPEN"):
        TrueI3BoardSnapshot(status="CLOSED")


def test_ledger_row():
    row = residual_ledger_row()
    assert row["status"] == "OPEN"
    assert row["owner"] == "operator"
    assert "True-I3 board closed" in row["blocks_claim"]
