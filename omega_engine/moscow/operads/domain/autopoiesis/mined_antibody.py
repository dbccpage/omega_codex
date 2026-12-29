from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Mapping, Sequence


@dataclass(frozen=True, slots=True)
class MinedAntibody:
    """A candidate antibody / immune rule mined from agent failure modes."""

    antibody_id: str
    failure_class: str
    target_pattern: str
    constraint_type: str
    operatorizability: str
    action: str
    severity: str
    description: str
    negative_fixture: str
    positive_fixture: str
    source_file: str
    evidence_sha256: str
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return {
            "antibody_id": self.antibody_id,
            "failure_class": self.failure_class,
            "target_pattern": self.target_pattern,
            "constraint_type": self.constraint_type,
            "operatorizability": self.operatorizability,
            "action": self.action,
            "severity": self.severity,
            "description": self.description,
            "negative_fixture": self.negative_fixture,
            "positive_fixture": self.positive_fixture,
            "source_file": self.source_file,
            "evidence_sha256": self.evidence_sha256,
            "pharmacy_status": "candidate",
            "authority_effect": self.authority_effect,
        }
