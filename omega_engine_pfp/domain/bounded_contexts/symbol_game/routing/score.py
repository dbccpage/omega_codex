"""Policy score and evaluation for routing policies.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from omega_engine_pfp.domain.entities.problem import CandidateSolver
from omega_engine_pfp.domain.entities.projection_receipt import TerminalStatus

from .corpus import FrozenCorpus

if TYPE_CHECKING:
    pass


@dataclass(frozen=True, slots=True)
class PolicyScore:
    """Evaluated performance score for a routing policy permutation."""

    policy: tuple[str, ...] = ()
    correct_terminal_count: int = 0
    false_terminal_count: int = 0
    total_attempts: int = 0
    terminal_statuses: tuple[str, ...] = ()
    policy_id: str | None = None
    corpus_id: str | None = None
    success_rate: float | None = None
    average_residual_drop: float | None = None
    efficiency: float | None = None

    @classmethod
    def create(
        cls,
        *,
        policy_id: str,
        corpus_id: str,
        success_rate: float,
        average_residual_drop: float,
        efficiency: float,
    ) -> PolicyScore:
        return cls(
            policy_id=policy_id,
            corpus_id=corpus_id,
            success_rate=success_rate,
            average_residual_drop=average_residual_drop,
            efficiency=efficiency,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy_id": self.policy_id,
            "corpus_id": self.corpus_id,
            "success_rate": self.success_rate,
            "average_residual_drop": self.average_residual_drop,
            "efficiency": self.efficiency,
        }

    @property
    def performance_key(self) -> tuple[int, int, int]:
        return (
            -self.correct_terminal_count,
            self.false_terminal_count,
            self.total_attempts,
        )

    @property
    def selection_key(self) -> tuple[int, int, int, tuple[str, ...]]:
        return (*self.performance_key, self.policy)


def evaluate_policy(
    solvers: tuple[CandidateSolver, ...] | tuple[Any, ...],
    policy: tuple[str, ...],
    corpus: FrozenCorpus,
) -> PolicyScore:
    """Evaluate a candidate solver policy across a frozen corpus."""
    from omega_engine_pfp.domain.entities.lab import OesosLab

    evaluator = OesosLab(solvers, policy=policy)
    receipts_list: list[Any] = []
    for problem in corpus.problems:
        first = evaluator.solve(problem)
        replay = evaluator.solve(problem)
        if first.to_wire_receipt().receipt_id != replay.to_wire_receipt().receipt_id:
            raise ValueError(
                "determinism replay mismatch for "
                f"packet {problem.envelope.packet_id} under policy {policy}"
            )
        receipts_list.append(first)
    receipts = tuple(receipts_list)
    exact_candidate = TerminalStatus.LAB_EXACT_CANDIDATE.value
    correct = sum(
        receipt.terminal_status.value == expected
        and (expected != exact_candidate or receipt.locally_resolved)
        for receipt, expected in zip(receipts, corpus.expected_terminal_statuses)
    )
    false_terminal = sum(
        receipt.terminal_status.value == exact_candidate
        and (expected != exact_candidate or not receipt.locally_resolved)
        for receipt, expected in zip(receipts, corpus.expected_terminal_statuses)
    )
    return PolicyScore(
        policy=policy,
        correct_terminal_count=correct,
        false_terminal_count=false_terminal,
        total_attempts=sum(len(receipt.attempts) for receipt in receipts),
        terminal_statuses=tuple(receipt.terminal_status.value for receipt in receipts),
    )


def paired_promotion_rescore(
    solvers: tuple[CandidateSolver, ...],
    baseline_policy: tuple[str, ...],
    proposed_policy: tuple[str, ...],
    corpus: FrozenCorpus,
) -> tuple[PolicyScore, PolicyScore]:
    """Rescore baseline and proposed policies in alternating order to verify determinism."""
    baseline_first = evaluate_policy(solvers, baseline_policy, corpus)
    proposed_first = evaluate_policy(solvers, proposed_policy, corpus)
    proposed_second = evaluate_policy(solvers, proposed_policy, corpus)
    baseline_second = evaluate_policy(solvers, baseline_policy, corpus)
    if baseline_first != baseline_second or proposed_first != proposed_second:
        raise ValueError(
            f"promotion paired rescore mismatch for corpus {corpus.corpus_id}"
        )
    return baseline_second, proposed_second
