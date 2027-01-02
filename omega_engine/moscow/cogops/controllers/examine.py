"""Map CLI strings onto ExecuteBout. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import ProbeId, SubjectKind
from omega_engine_cognitive_operations.use_cases.run_bout import ExecuteBout


def to_command(
    kind: str,
    path: str,
    probes: list[str] | None,
) -> Result[ExecuteBout, Refusal]:
    try:
        parsed_kind = SubjectKind(kind)
    except ValueError:
        return Err(Refusal(RefusalCode.UNKNOWN_KIND, kind))
    parsed: tuple[ProbeId, ...] | None = None
    if probes is not None:
        items: list[ProbeId] = []
        for probe in probes:
            try:
                items.append(ProbeId(probe))
            except ValueError:
                return Err(Refusal(RefusalCode.UNKNOWN_PROBE, probe))
        parsed = tuple(items)
    return Ok(ExecuteBout(kind=parsed_kind, path=path, probes=parsed))
