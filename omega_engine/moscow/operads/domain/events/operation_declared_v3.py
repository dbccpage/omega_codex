from __future__ import annotations

from abc import ABC
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
from typing import Any, Dict, Tuple
from ..value_objects.authority import AuthorityEffect
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import (
    CausationId,
    CorrelationId,
    DocumentId,
    EstateRef,
    OperationId,
    SkillId,
)
from .domain_events_support import _event_value
from .domain_event_v3 import DomainEventV3


@dataclass(frozen=True, slots=True)
class OperationDeclaredV3(DomainEventV3):
    operation_id: OperationId = OperationId("op")
    skill_id: SkillId = SkillId("skill")
    colour_in: Tuple[str, ...] = ()
    colour_out: str = ""
    authority_ceiling: AuthorityEffect = AuthorityEffect.NONE
