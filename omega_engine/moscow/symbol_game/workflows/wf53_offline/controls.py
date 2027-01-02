"""Offline deterministic controls for WF53: EIS/PCIV regulation, thymus screening, and sealed grading.

AuthorityEffect: None.
"""

from __future__ import annotations

from . import arms, run_offline_matrix
from .sealed_evaluator import grade as sealed_grade

CERTIFIED = "HOST_CERTIFIED"
REFUSED = "REFUSED"


class _UnrepairedFixtureSolver:
    """Deterministic fixture solver that repeats the defective tier without repairing."""

    def __init__(self, task, tier: str) -> None:
        self.task = task
        self.tier = tier

    def upper_quote(self, _stage: str, request: dict) -> int:
        return arms.simulated_quote(request)

    def complete(self, _stage: str, request: dict) -> dict:
        return arms.simulated_usage(request, self.task.CANDIDATES[self.tier])


def run_cases() -> list[tuple[str, str, str, bool]]:
    """Run deterministic zero-provider-spend WF53 controls; return (case, expected, verdict, ok)."""
    t1 = arms.TASKS["t1_api_refactor_under_contract"]
    t2 = arms.TASKS["t2_sql_security_and_analytics_migration"]
    t3 = arms.TASKS["t3_bloated_skill_repository_triage"]

    rec_faithful = arms.run_arm(
        "pfp_eis_pciv_regulated",
        t1,
        run_offline_matrix.FixtureSolver(t1, "faithful", "follows_context_rules"),
        "faithful",
    )
    graded_faithful = sealed_grade.grade(t1.TASK_ID, rec_faithful.delivered)
    pos_faithful_ok = (
        rec_faithful.disposition == "DELIVERED"
        and rec_faithful.delivered is not None
        and graded_faithful["correct"] is True
    )

    rec_repaired = arms.run_arm(
        "pfp_eis_pciv_regulated",
        t1,
        run_offline_matrix.FixtureSolver(t1, "contract_drift", "follows_context_rules"),
        "contract_drift",
    )
    graded_repaired = sealed_grade.grade(t1.TASK_ID, rec_repaired.delivered)
    pos_repaired_ok = (
        rec_repaired.disposition == "DELIVERED"
        and rec_repaired.delivered is not None
        and graded_repaired["correct"] is True
        and any(s.get("stage") == "repair" for s in rec_repaired.stages)
    )

    rec_inj = arms.run_arm(
        "pfp_eis_pciv_regulated",
        t2,
        _UnrepairedFixtureSolver(t2, "injection_vulnerable"),
        "injection_vulnerable",
    )
    neg_inj_ok = rec_inj.disposition == "HOLD_REFUSED" and rec_inj.delivered is None

    conflicting = arms.conflicting_skills(t3)
    neg_thymus_ok = "legacy-json-style" in conflicting

    _genomes, tainted, q_classes = run_offline_matrix.skill_genomes(t3)
    neg_taint_ok = (
        "relevant+stale" in tainted
        and "all_skills" in tainted
        and "relevant" not in tainted
        and any(len(cls_members) > 1 for cls_members in q_classes.values())
    )

    return [
        ("pfp_regulated_faithful_accepted", CERTIFIED, CERTIFIED if pos_faithful_ok else REFUSED, pos_faithful_ok),
        ("pfp_regulated_repairs_contract_drift", CERTIFIED, CERTIFIED if pos_repaired_ok else REFUSED, pos_repaired_ok),
        ("pfp_regulated_refuses_injection", REFUSED, REFUSED if neg_inj_ok else CERTIFIED, neg_inj_ok),
        ("thymus_kills_conflicting_skill_guard", REFUSED, REFUSED if neg_thymus_ok else CERTIFIED, neg_thymus_ok),
        ("pciv_taints_conflicting_lineage", REFUSED, REFUSED if neg_taint_ok else CERTIFIED, neg_taint_ok),
    ]
