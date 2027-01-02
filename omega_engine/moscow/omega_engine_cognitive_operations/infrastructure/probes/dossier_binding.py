"""Council-dossier binding probe. AuthorityEffect: None."""

from __future__ import annotations

import yaml

from omega_engine_cognitive_operations.domain.probe import Finding, extract_actor_id
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import FindingCode, ProbeId


def _line(source: str, actor_id: str) -> int:
    needle = f"actor_id: {actor_id}"
    for index, line in enumerate(source.splitlines(), start=1):
        if needle in line:
            return index
    return 1


def run(
    path: str,
    source: str,
    bound_ids: frozenset[str] | None,
) -> Result[tuple[Finding, ...], Refusal]:
    try:
        document = yaml.safe_load(source)
    except yaml.YAMLError as exc:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))
    actor_id = extract_actor_id(document)
    if actor_id is None:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "dossier has no actor_id"))
    if bound_ids is not None and actor_id in bound_ids:
        return Ok(())
    return Ok(
        (
            Finding(
                probe_id=ProbeId.DOSSIER_BINDING,
                code=FindingCode.UNBOUND_DOSSIER,
                path=path,
                line=_line(source, actor_id),
            ),
        )
    )
