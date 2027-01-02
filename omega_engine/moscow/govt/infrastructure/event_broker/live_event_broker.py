"""Live Event Broker and Outbox Dispatcher.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import logging
from collections import defaultdict
from collections.abc import Callable
from datetime import datetime, timezone
from typing import Any

from ..storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork

logger = logging.getLogger(__name__)

EventHandler = Callable[[dict[str, Any]], None]


class LiveEventBroker:
    """Manages event publication, in-memory pub/sub, and outbox polling/dispatching."""

    def __init__(self) -> None:
        self._subscribers: dict[str, list[EventHandler]] = defaultdict(list)

    def subscribe(self, event_type: str, handler: EventHandler) -> None:
        """Subscribes a handler callback to an event type (or '*' for all events)."""
        if handler not in self._subscribers[event_type]:
            self._subscribers[event_type].append(handler)

    def unsubscribe(self, event_type: str, handler: EventHandler) -> None:
        """Unsubscribes a handler callback."""
        if handler in self._subscribers[event_type]:
            self._subscribers[event_type].remove(handler)

    def publish_direct(self, event_type: str, payload: dict[str, Any]) -> None:
        """Directly invokes all registered subscribers for the given event type."""
        self._publish(event_type, payload, propagate_errors=False)

    def _publish(
        self,
        event_type: str,
        payload: dict[str, Any],
        *,
        propagate_errors: bool,
    ) -> None:
        for subscription, handlers in (
            (event_type, self._subscribers.get(event_type, [])),
            ("*", self._subscribers.get("*", [])),
        ):
            for handler in list(handlers):
                try:
                    handler(payload)
                except Exception:
                    logger.exception(
                        "Error in %s subscriber for %s", subscription, event_type
                    )
                    if propagate_errors:
                        raise

    def dispatch_pending_outbox(
        self,
        uow: SqliteGovernanceUnitOfWork,
        max_batch: int = 100,
    ) -> int:
        """Polls and dispatches pending events from SQLite governance_outbox."""
        conn = uow.connection
        cursor = conn.cursor()

        cursor.execute(
            """
            SELECT outbox_id, event_id, event_type, payload_json, retry_count
            FROM governance_outbox
            WHERE status = 'PENDING'
            ORDER BY created_at ASC
            LIMIT ?
            """,
            (max_batch,),
        )
        rows = cursor.fetchall()
        if not rows:
            return 0

        dispatched_count = 0
        now_iso = datetime.now(timezone.utc).isoformat()

        for row in rows:
            outbox_id = row["outbox_id"]
            event_type = row["event_type"]
            payload_json = row["payload_json"]
            retry_count = row["retry_count"]

            try:
                payload = json.loads(payload_json)
                self._publish(event_type, payload, propagate_errors=True)

                cursor.execute(
                    """
                    UPDATE governance_outbox
                    SET status = 'PROCESSED', processed_at = ?
                    WHERE outbox_id = ?
                    """,
                    (now_iso, outbox_id),
                )
                dispatched_count += 1
            except Exception as e:
                new_retry = retry_count + 1
                new_status = "FAILED" if new_retry >= 3 else "PENDING"
                cursor.execute(
                    """
                    UPDATE governance_outbox
                    SET retry_count = ?, status = ?
                    WHERE outbox_id = ?
                    """,
                    (new_retry, new_status, outbox_id),
                )
                logger.error(f"Failed to dispatch outbox message {outbox_id}: {e}")

        conn.commit()
        return dispatched_count
