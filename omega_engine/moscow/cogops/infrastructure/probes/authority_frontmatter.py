"""Authority frontmatter probe. AuthorityEffect: None."""

from __future__ import annotations

import yaml

from omega_engine_cognitive_operations.domain.probe import Finding, authority_codes
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import ProbeId


def _frontmatter_lines(source: str) -> Result[tuple[str, ...] | None, Refusal]:
    lines = source.splitlines()
    if not lines or lines[0].rstrip() != "---":
        return Ok(None)
    for end, line in enumerate(lines[1:], start=1):
        if line.rstrip() == "---":
            return Ok(tuple(lines[1:end]))
    return Err(
        Refusal(RefusalCode.UNREADABLE_SUBJECT, "frontmatter is not closed")
    )


def _mapping(source: str) -> Result[object, Refusal]:
    front = _frontmatter_lines(source)
    if front.is_err():
        return Err(front.unwrap_err())
    lines = front.unwrap()
    if lines is None:
        return Ok(None)
    try:
        loaded = yaml.safe_load("\n".join(lines))
    except yaml.YAMLError as exc:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))
    if loaded is None:
        return Ok({})
    if type(loaded) is not dict:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "frontmatter is not a mapping"))
    return Ok(loaded)


def _line(source: str, key: str) -> int:
    front = _frontmatter_lines(source)
    if front.is_err() or front.unwrap() is None:
        return 1
    for index, line in enumerate(front.unwrap(), start=2):
        stripped = line.lstrip()
        if stripped.startswith(f"{key}:") or stripped.startswith(f"{key} :"):
            return index
    return 1


def run(path: str, source: str) -> Result[tuple[Finding, ...], Refusal]:
    loaded = _mapping(source)
    if loaded.is_err():
        return Err(loaded.unwrap_err())
    findings = tuple(
        Finding(
            probe_id=ProbeId.AUTHORITY_FRONTMATTER,
            code=code,
            path=path,
            line=_line(source, key),
        )
        for code, key in authority_codes(loaded.unwrap())
    )
    return Ok(findings)
