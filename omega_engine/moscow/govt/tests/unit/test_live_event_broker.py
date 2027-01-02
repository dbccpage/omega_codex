"""Unit tests for Live Event Broker and Outbox Dispatching.

AuthorityEffect: None.
"""

from omega_engine_governance.domain.shared_kernel.events.domain_event import DomainEvent
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from omega_engine_governance.infrastructure.event_broker.live_event_broker import LiveEventBroker
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SampleCouncilEvent(DomainEvent):
    pass


def test_broker_direct_publish_and_wildcard_subscription() -> None:
    broker = LiveEventBroker()
    received_specific: list[dict] = []
    received_wildcard: list[dict] = []

    broker.subscribe("SampleCouncilEvent", lambda p: received_specific.append(p))
    broker.subscribe("*", lambda p: received_wildcard.append(p))

    broker.publish_direct("SampleCouncilEvent", {"topic": "Architecture Review", "status": "CONVENED"})

    assert len(received_specific) == 1
    assert received_specific[0]["topic"] == "Architecture Review"
    assert len(received_wildcard) == 1


def test_outbox_polling_and_dispatch() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    broker = LiveEventBroker()
    dispatched_payloads: list[dict] = []

    broker.subscribe("SampleCouncilEvent", lambda p: dispatched_payloads.append(p))

    evt = SampleCouncilEvent(
        event_id=Identifier("evt-123"),
        aggregate_id=Identifier("session-abc"),
        event_type="SampleCouncilEvent",
        occurred_at=UtcTimestamp.now(),
        version=SequenceNumber(1),
        payload_digest=Digest("0"*64),
    )

    with uow:
        uow.record_event(evt, aggregate_type="DeliberationSession")

    # Dispatch pending outbox
    dispatched_count = broker.dispatch_pending_outbox(uow)

    assert dispatched_count == 1
    assert len(dispatched_payloads) == 1
    assert dispatched_payloads[0]["aggregate_id"] == "session-abc"

    # Subsequent dispatch returns 0 (already processed)
    assert broker.dispatch_pending_outbox(uow) == 0
    uow.close()


def test_outbox_keeps_failed_delivery_pending_for_retry() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    broker = LiveEventBroker()
    received: list[dict[str, object]] = []

    def fail_delivery(_: dict[str, object]) -> None:
        raise RuntimeError("subscriber failed")

    broker.subscribe("SampleCouncilEvent", fail_delivery)
    event = SampleCouncilEvent(
        event_id=Identifier("evt-retry-001"),
        aggregate_id=Identifier("session-retry"),
        event_type="SampleCouncilEvent",
        occurred_at=UtcTimestamp.now(),
        version=SequenceNumber(1),
        payload_digest=Digest("d" * 64),
    )

    with uow:
        uow.record_event(event, aggregate_type="DeliberationSession")

    assert broker.dispatch_pending_outbox(uow) == 0
    row = uow.connection.execute(
        "SELECT status, retry_count FROM governance_outbox"
    ).fetchone()
    assert tuple(row) == ("PENDING", 1)

    broker.unsubscribe("SampleCouncilEvent", fail_delivery)
    broker.subscribe("SampleCouncilEvent", received.append)

    assert broker.dispatch_pending_outbox(uow) == 1
    assert received[0]["aggregate_id"] == "session-retry"
    uow.close()
