"""Koroviev Debate Role: Structural Critic & Anti-Skill AST Prosecution.

Runs the anti-skill AST checkers from omega_engine.moscow.operads.domain.anti_skills
against candidate diffs or source code before passing candidate proposals to Old Man.
Emits blocking prosecution objections on structural defects rather than generic prose.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from omega_engine.moscow.operads.domain.anti_skills import (
    AstAntiSkillFinding,
    scan_candidate_ast_for_anti_skills,
)
from omega_engine_woland.domain.evidence import (
    CritiqueStatus,
    StructuredCritiqueV1,
)


@dataclass(frozen=True, slots=True)
class KorovievProsecutionV1:
    """Typed prosecution outcome emitted by Koroviev during retinue debate."""

    candidate_id: str
    blocking: bool
    findings: tuple[AstAntiSkillFinding, ...]
    statement: str
    passed_to_old_man: bool
    cause_of_death: str
    structured_critique: StructuredCritiqueV1
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, Any]:
        return {
            "candidate_id": self.candidate_id,
            "blocking": self.blocking,
            "findings": [f.to_dict() for f in self.findings],
            "statement": self.statement,
            "passed_to_old_man": self.passed_to_old_man,
            "cause_of_death": self.cause_of_death,
            "structured_critique": self.structured_critique.to_dict(),
            "authority_effect": self.authority_effect,
        }


class KorovievDebateRole:
    """Woland Retinue Gate: Koroviev Structural Critic & AST Prosecutor.

    Applies Lefschetz adversarial dialectic and OEWAS AST anti-skill checking
    against candidate diffs to catch syntax errors, bare exceptions, swallowed errors,
    mutable defaults, and uncontracted operations before Old Man adjudication.
    """

    def __init__(self, fail_fast: bool = True) -> None:
        self.fail_fast = fail_fast

    def prosecute_candidate_diff(
        self,
        candidate_id: str,
        candidate_diff_or_code: str | bytes,
        *,
        context: Mapping[str, Any] | None = None,
    ) -> KorovievProsecutionV1:
        """Prosecutes a candidate patch or source diff against OEWAS anti-skill AST checkers.

        Emits a blocking objection if any AST anti-skill violations are discovered.
        Only candidates with zero blocker findings pass through to Old Man.
        """
        del context
        findings = scan_candidate_ast_for_anti_skills(candidate_diff_or_code)

        blockers = [f for f in findings if f.severity in ("BLOCKER", "CRITICAL", "MAJOR")]

        if blockers:
            primary = blockers[0]
            statement = (
                f"Koroviev Prosecution Kill: Anti-skill AST violation '{primary.kind}' at "
                f"line {primary.line_number}, col {primary.column}: {primary.description}. "
                f"Total defects found: {len(findings)}."
            )
            cause_of_death = f"KILLED_BY_KOROVIEV: {primary.kind}"
            critique = StructuredCritiqueV1(
                status=CritiqueStatus.STRUCTURED,
                blocking=True,
                counterexample=statement,
                challenge_kind="LOGIC",
            )
            return KorovievProsecutionV1(
                candidate_id=candidate_id,
                blocking=True,
                findings=findings,
                statement=statement,
                passed_to_old_man=False,
                cause_of_death=cause_of_death,
                structured_critique=critique,
            )

        # Clean candidate passes AST prosecution through to Old Man
        statement = (
            f"Koroviev Prosecution Passed: Candidate '{candidate_id}' cleared all AST anti-skill "
            f"checks with zero blocker findings. Passed to Old Man for terminal evaluation."
        )
        critique = StructuredCritiqueV1(
            status=CritiqueStatus.STRUCTURED,
            blocking=False,
            counterexample="",
            challenge_kind="LOGIC",
        )
        return KorovievProsecutionV1(
            candidate_id=candidate_id,
            blocking=False,
            findings=findings,
            statement=statement,
            passed_to_old_man=True,
            cause_of_death="",
            structured_critique=critique,
        )
