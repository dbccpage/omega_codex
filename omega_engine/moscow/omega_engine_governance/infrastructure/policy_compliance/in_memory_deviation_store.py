from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.policy_compliance.deviation_record import DeviationRecord


@dataclass(slots=True)
class InMemoryDeviationStore:
    _records: dict[str, DeviationRecord] = field(default_factory=dict)

    def store(self, record: DeviationRecord) -> None:
        self._records[record.id.value] = record

    def find_by_rule(self, rule_id: str) -> list[DeviationRecord]:
        return [r for r in self._records.values() if r.rule_id == rule_id]
