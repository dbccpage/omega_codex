from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Dict

from ..errors import DomainInvariantError
from ..value_objects.authority import AuthorityEffect
from ..value_objects.identifier import (
    CausationId,
    CorrelationId,
)
from .domain_events_support import _event_value


@dataclass(frozen=True, slots=True)
class DomainEventV3(ABC):
    """Abstract immutable domain event base class for OEWAS and cross-system event streams."""

    event_id: str
    occurred_at: datetime
    correlation_id: CorrelationId
    causation_id: CausationId
    authority_effect: AuthorityEffect = AuthorityEffect.NONE
    schema_version: int = 1

    def __post_init__(self) -> None:
        if not isinstance(self.event_id, str) or not self.event_id.strip():
            raise ValueError(f"{type(self).__name__} event_id must be a non-empty string")
        if not isinstance(self.occurred_at, datetime):
            raise TypeError(
                f"{type(self).__name__} occurred_at must be a datetime, got {type(self.occurred_at).__name__}"
            )
        if self.occurred_at.tzinfo is None or self.occurred_at.tzinfo.utcoffset(self.occurred_at) is None:
            raise DomainInvariantError(
                code="TIMEZONE_REQUIRED",
                message=f"{type(self).__name__} occurred_at must be a timezone-aware datetime",
                locus=f"{type(self).__name__}.__post_init__",
            )
        if not isinstance(self.correlation_id, CorrelationId):
            raise TypeError(
                f"{type(self).__name__} correlation_id must be a CorrelationId, got {type(self.correlation_id).__name__}"
            )
        if not isinstance(self.causation_id, CausationId):
            raise TypeError(
                f"{type(self).__name__} causation_id must be a CausationId, got {type(self.causation_id).__name__}"
            )
        if not isinstance(self.authority_effect, AuthorityEffect):
            raise TypeError(
                f"{type(self).__name__} authority_effect must be an AuthorityEffect, got {type(self.authority_effect).__name__}"
            )
        if isinstance(self.schema_version, bool) or not isinstance(self.schema_version, int) or self.schema_version < 1:
            raise DomainInvariantError(
                code="INVALID_SCHEMA_VERSION",
                message=f"{type(self).__name__} schema_version must be integer >= 1, got {self.schema_version!r}",
                locus=f"{type(self).__name__}.__post_init__",
            )

    @property
    def event_name(self) -> str:
        return self.__class__.__name__

    def to_dict(self) -> Dict[str, Any]:
        """Convert domain event to canonical serializable dictionary."""
        result: Dict[str, Any] = {
            "event_id": self.event_id,
            "event_type": self.event_name,
            "occurred_at": self.occurred_at.isoformat(),
            "correlation_id": str(self.correlation_id),
            "causation_id": str(self.causation_id),
            "authority_effect": str(self.authority_effect.value),
            "schema_version": self.schema_version,
        }
        for field_name in self.__dataclass_fields__:
            if field_name not in result:
                result[field_name] = _event_value(getattr(self, field_name))
        return result

    @classmethod
    def create(
        cls,
        event_id: str,
        correlation_id: str,
        causation_id: str,
        occurred_at: datetime | None = None,
        authority_effect: AuthorityEffect = AuthorityEffect.NONE,
        **kwargs,
    ):
        ts = occurred_at if occurred_at is not None else datetime.now(timezone.utc)
        return cls(
            event_id=event_id,
            occurred_at=ts,
            correlation_id=CorrelationId(correlation_id),
            causation_id=CausationId(causation_id),
            authority_effect=authority_effect,
            **kwargs,
        )
