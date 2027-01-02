"""Antibody proposals. They do not write the subject. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.value_objects import (
    FindingCode,
    ProbeId,
    RepairClass,
)

_REPAIR = {
    FindingCode.VACUOUS_TEST: RepairClass.ADD_ASSERTION,
    FindingCode.UNDECLARED_AUTHORITY: RepairClass.DECLARE_AUTHORITY_NONE,
    FindingCode.AUTHORITY_MINT: RepairClass.DECLARE_AUTHORITY_NONE,
    FindingCode.UNBOUND_DOSSIER: RepairClass.BIND_DOSSIER,
    FindingCode.OUTER_IMPORT: RepairClass.REMOVE_OUTER_IMPORT,
}


@dataclass(frozen=True, slots=True, eq=True)
class Antibody:
    probe_id: ProbeId
    code: FindingCode
    path: str
    line: int
    repair_class: RepairClass
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("antibody AuthorityEffect is None")
        if self.repair_class is not _REPAIR[self.code]:
            raise ValueError("repair class does not match the finding")


def antibody_for(probe_id: ProbeId, code: FindingCode, path: str, line: int) -> Antibody:
    return Antibody(
        probe_id=probe_id,
        code=code,
        path=path,
        line=line,
        repair_class=_REPAIR[code],
    )
