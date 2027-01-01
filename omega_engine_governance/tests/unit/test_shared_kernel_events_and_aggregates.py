"""Unit tests for omega_engine_governance Result, Events, Entities, and Commands.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

import pytest

from omega_engine_governance.domain.shared_kernel import (
    AggregateRoot,
    Digest,
    DigestKind,
    DomainEvent,
    DomainInvariantError,
    Entity,
    Err,
    Identifier,
    IdKind,
    Ok,
    Result,
    SequenceNumber,
    TimestampUtc,
)


@dataclass(frozen=True, slots=True)
class SampleDomainEvent(DomainEvent):
    """Concrete domain event for testing."""


@dataclass(slots=True, eq=False)
class SampleEntity(Entity[Identifier]):
    """Concrete entity for testing identity equality."""

    name: str = ""


@dataclass(slots=True, eq=False)
class SampleAggregate(AggregateRoot[Identifier]):
    """Concrete aggregate root for testing."""

    name: str = ""


def test_entity_identity_equality_semantics() -> None:
    id1 = Identifier("ent-001", IdKind.GENERIC)
    id2 = Identifier("ent-002", IdKind.GENERIC)

    e1 = SampleEntity(id=id1, name="Original Name")
    e2 = SampleEntity(id=id1, name="Modified Name")
    e3 = SampleEntity(id=id2, name="Original Name")

    # Entity equality must be based strictly on ID, not attributes
    assert e1 == e2
    assert hash(e1) == hash(e2)
    assert e1 != e3


def test_aggregate_event_recording_and_id_mismatch_refusal() -> None:
    agg_id = Identifier("agg-001", IdKind.GENERIC)
    agg = SampleAggregate(id=agg_id, name="Test Aggregate")

    assert agg.version == SequenceNumber(0)
    assert len(agg.uncommitted_events()) == 0

    wrong_version_event = SampleDomainEvent(
        event_id=Identifier("evt-wrong-version", IdKind.EVENT),
        aggregate_id=agg_id,
        event_type="WRONG_VERSION_EVENT",
        occurred_at=TimestampUtc.now(),
        version=SequenceNumber(99),
        payload_digest=Digest("f" * 64, DigestKind.SHA256),
    )
    with pytest.raises(DomainInvariantError, match="EVENT_VERSION_MISMATCH"):
        agg.record_event(wrong_version_event)
    assert agg.version == SequenceNumber(0)
    assert agg.uncommitted_events() == ()

    valid_event = SampleDomainEvent(
        event_id=Identifier("evt-001", IdKind.EVENT),
        aggregate_id=agg_id,
        event_type="SAMPLE_EVENT",
        occurred_at=TimestampUtc.now(),
        version=SequenceNumber(1),
        payload_digest=Digest("a" * 64, DigestKind.SHA256),
    )

    agg.record_event(valid_event)
    assert agg.version == SequenceNumber(1)
    assert len(agg.uncommitted_events()) == 1

    # Attempting to record event for a foreign aggregate ID must raise DomainInvariantError
    foreign_event = SampleDomainEvent(
        event_id=Identifier("evt-002", IdKind.EVENT),
        aggregate_id=Identifier("foreign-agg", IdKind.GENERIC),
        event_type="FOREIGN_EVENT",
        occurred_at=TimestampUtc.now(),
        version=SequenceNumber(2),
        payload_digest=Digest("b" * 64, DigestKind.SHA256),
    )
    with pytest.raises(DomainInvariantError):
        agg.record_event(foreign_event)

    agg.clear_events()
    assert len(agg.uncommitted_events()) == 0


def test_result_monad_railway_oriented_behavior() -> None:
    ok: Result[int, str] = Ok(42)
    err: Result[int, str] = Err("Something failed")

    assert ok.is_ok()
    assert not ok.is_err()
    assert ok.unwrap() == 42
    assert ok.map(lambda x: x * 2).unwrap() == 84

    assert err.is_err()
    assert not err.is_ok()
    assert err.unwrap_err() == "Something failed"
    assert err.map(lambda x: x * 2).unwrap_err() == "Something failed"

    # and_then chaining
    bound = ok.and_then(lambda x: Ok(str(x)))
    assert bound.unwrap() == "42"
