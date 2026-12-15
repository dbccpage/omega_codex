from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True)
class Finding:
    """An interrogation finding or unmet proof obligation emitted by O^-."""

    finding_id: str
    description: str
    severity: str = "OBSTRUCTION"
    rule_id: str = "PRIME_00"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.finding_id == other.finding_id
            and self.description == other.description
            and self.severity == other.severity
            and self.rule_id == other.rule_id
        )

