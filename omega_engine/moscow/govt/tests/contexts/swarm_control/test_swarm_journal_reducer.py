"""STORY-030-003: append-only journal + packet state reducer."""

from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.journal_reducer import (
    reduce_events,
)
from omega_engine_governance.domain.swarm_control.event_journal import (
    EventJournal,
)
from omega_engine_governance.domain.swarm_control.illegal_transition import (
    IllegalTransition,
)
from omega_engine_governance.domain.swarm_control.journal_event import (
    JournalEvent,
)
from omega_engine_governance.domain.swarm_control.packet_state import (
    PacketState,
)

def _ev(seq: int, packet: str, to: PacketState) -> JournalEvent:
    return JournalEvent(seq=seq, event_type="transition", packet_id=packet, to_state=to)

def test_illegal_transition_refused():
    events = [
        _ev(0, "p1", PacketState.ADMITTED),
        _ev(1, "p1", PacketState.MERGED),  # illegal skip
    ]
    with pytest.raises(IllegalTransition) as ei:
        reduce_events(events, "p1")
    assert ei.value.src is PacketState.ADMITTED
    assert ei.value.dst is PacketState.MERGED

def test_replay_identical_state():
    events = [
        _ev(0, "p1", PacketState.ADMITTED),
        _ev(1, "p1", PacketState.DEVELOPING),
        _ev(2, "p1", PacketState.CANDIDATE_BOUND),
        _ev(3, "p1", PacketState.AWAITING_HUMAN),
        _ev(4, "p1", PacketState.READY_FOR_LICENSE),
        _ev(5, "p1", PacketState.MERGED),
        _ev(6, "p1", PacketState.PRUNED),
    ]
    assert reduce_events(events, "p1") is PacketState.PRUNED
    assert reduce_events(events, "p1") is PacketState.PRUNED

def test_journal_append_only_no_rewrite():
    j = EventJournal()
    j.append(_ev(0, "p1", PacketState.ADMITTED))
    with pytest.raises(AttributeError, match="JOURNAL_REWRITE_FORBIDDEN"):
        j.rewrite_forbidden()
    with pytest.raises(ValueError, match="SEQUENCE_GAP|SEQUENCE_DUPLICATE"):
        j.append(_ev(0, "p1", PacketState.DEVELOPING))

def test_sequence_gap_fails_closed():
    j = EventJournal()
    j.append(_ev(0, "p1", PacketState.ADMITTED))
    with pytest.raises(ValueError, match="SEQUENCE_GAP"):
        j.append(_ev(2, "p1", PacketState.DEVELOPING))

def test_schema_version_present():
    e = _ev(0, "p1", PacketState.ADMITTED)
    assert e.schema_version == "1"
