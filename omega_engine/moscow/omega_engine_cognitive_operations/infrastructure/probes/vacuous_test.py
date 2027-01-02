"""Vacuous-test probe. AuthorityEffect: None."""

from __future__ import annotations

import ast

from omega_engine_cognitive_operations.domain.probe import Finding, vacuous_test_lines
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.domain.value_objects import FindingCode, ProbeId


def run(path: str, source: str) -> Result[tuple[Finding, ...], Refusal]:
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, f"syntax: {exc}"))
    findings = tuple(
        Finding(
            probe_id=ProbeId.VACUOUS_TEST,
            code=FindingCode.VACUOUS_TEST,
            path=path,
            line=line,
        )
        for line in vacuous_test_lines(tree)
    )
    return Ok(findings)
