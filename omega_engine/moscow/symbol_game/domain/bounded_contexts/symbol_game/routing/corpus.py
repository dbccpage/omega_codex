"""Frozen corpus value object for policy routing evaluation.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.entities.problem import RuntimeProblem
from omega_engine_pfp.domain.shared_kernel.canonical import domain_digest


@dataclass(frozen=True, slots=True)
class FrozenCorpus:
    """Immutable corpus of problems and expected terminal statuses for policy routing."""

    corpus_id: str
    problems: tuple[RuntimeProblem, ...] = ()
    expected_terminal_statuses: tuple[str, ...] = ()
    corpus_sha256: str | None = None
    sample_ids: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.problems or self.expected_terminal_statuses:
            if len(self.problems) != len(self.expected_terminal_statuses):
                raise ValueError("frozen corpus requires one external label per problem")
            packet_ids = tuple(problem.envelope.packet_id for problem in self.problems)
            if len(packet_ids) != len(set(packet_ids)):
                raise ValueError("frozen corpus packet ids must be unique")

    @classmethod
    def create(
        cls,
        *,
        corpus_id: str,
        corpus_sha256: str,
        sample_ids: Sequence[str],
    ) -> FrozenCorpus:
        return cls(
            corpus_id=corpus_id,
            corpus_sha256=str(corpus_sha256),
            sample_ids=tuple(sample_ids),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "corpus_id": self.corpus_id,
            "corpus_sha256": self.corpus_sha256,
            "sample_ids": list(self.sample_ids),
        }

    @property
    def digest(self) -> str:
        return domain_digest(
            "omega.oesos.frozen-corpus.v1",
            {
                "corpus_id": self.corpus_id,
                "cases": tuple(
                    {
                        "packet_id": problem.envelope.packet_id,
                        "runtime_id": problem.runtime_id,
                        "expected_terminal_status": expected,
                    }
                    for problem, expected in zip(
                        self.problems,
                        self.expected_terminal_statuses,
                    )
                ),
            },
        )
