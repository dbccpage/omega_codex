"""
Operad Budget Gate Service.
===========================

Verifies line count (<=300 lines) and byte size (<=20,480 bytes) budgets
across SKILL.md packages to prevent LLM context bloat.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Dict, List, Optional
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.skill_source_error import SkillSourceError
from ...domain.operad.skill_source_port import SkillSourcePort

from omega_engine.moscow.operads.domain.operad import (
    EvidenceObservation,
    EvidenceReceipt,
    EvidenceType,
)

MAX_SKILL_LINES = 300
MAX_SKILL_BYTES = 20480


class OperadBudgetService:
    """Service for auditing skill documentation budgets."""

    def __init__(self, sources: SkillSourcePort) -> None:
        self.sources = sources

    def audit_skill_file(self, skill_path: Path) -> Result[dict, SkillSourceError]:
        loaded = self.sources.read_text(skill_path)
        if loaded.is_err:
            return loaded
        content = loaded.value
        lines = content.splitlines()
        num_lines = len(lines)
        num_bytes = len(content.encode("utf-8"))
        passed = num_lines <= MAX_SKILL_LINES and num_bytes <= MAX_SKILL_BYTES
        return Ok(
            {
                "path": str(skill_path),
                "name": skill_path.parent.name,
                "lines": num_lines,
                "bytes": num_bytes,
                "passed": passed,
            }
        )

    def audit_skills_directory(self, skills_dir: Path) -> EvidenceReceipt:
        discovered = self.sources.discover(skills_dir)
        if discovered.is_err:
            return EvidenceReceipt(
                receipt_id="receipt_budget_audit_unavailable",
                evidence_type=EvidenceType.BUDGET_AUDIT,
                passed=False,
                observations=(
                    EvidenceObservation("error", f"Directory unavailable: {skills_dir}"),
                ),
                metadata={"skills_dir": str(skills_dir)},
            )
        results = []
        observations = []
        all_passed = True

        for p in discovered.value:
            audit = self.audit_skill_file(p)
            if audit.is_err:
                all_passed = False
                observations.append(EvidenceObservation("source_unreadable", str(audit.error)))
                continue
            res = audit.value
            results.append(res)
            if not res.get("passed", False):
                all_passed = False
                observations.append(
                    EvidenceObservation(
                        f"budget_breach_{res['name']}",
                        f"{res.get('lines', 0)} lines / {res.get('bytes', 0)} bytes",
                    )
                )

        observations.append(EvidenceObservation("total_skills_audited", len(results)))
        observations.append(EvidenceObservation("all_skills_within_budget", all_passed))

        return EvidenceReceipt(
            receipt_id=f"receipt_budget_audit_{len(results)}_skills",
            evidence_type=EvidenceType.BUDGET_AUDIT,
            passed=all_passed,
            observations=tuple(observations),
            metadata={"skills_dir": str(skills_dir)},
        )
