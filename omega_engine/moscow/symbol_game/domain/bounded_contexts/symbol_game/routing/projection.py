"""Routing policy projector.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.entities.packet_envelope import PacketEnvelopeV2
from omega_engine_pfp.domain.entities.problem import CandidateSolver
from omega_engine_pfp.domain.entities.projection_receipt import (
    Obstruction,
    ProjectionReceipt,
)
from omega_engine_pfp.domain.shared_kernel.canonical import domain_digest, freeze

from .corpus import FrozenCorpus
from .score import PolicyScore, evaluate_policy

TERMINALIZER_ID: str = "routing-policy-terminalizer-v1"


@dataclass(frozen=True, slots=True)
class RoutingPolicyProjector:
    """Projector for routing policy permutations against frozen corpus objectives."""

    solvers: tuple[CandidateSolver, ...]
    corpus: FrozenCorpus
    baseline: PolicyScore
    target: PolicyScore
    solver_registry_hash: str
    held_out_corpus_digest: str
    projector_id: str = "routing-policy-projector-v1"

    @property
    def solver_ids(self) -> tuple[str, ...]:
        return tuple(solver.manifest.solver_id for solver in self.solvers)

    @property
    def config_digest(self) -> str:
        return domain_digest(
            "omega.oesos.projector-config.v1",
            {
                "projector_id": self.projector_id,
                "corpus_digest": self.corpus.digest,
                "held_out_corpus_digest": self.held_out_corpus_digest,
                "solver_registry_hash": self.solver_registry_hash,
                "baseline": self.baseline,
                "target": self.target,
                "terminalizer_id": TERMINALIZER_ID,
            },
        )

    def meaning(self, state: Any) -> Any:
        return tuple(str(item) for item in state)

    def skeleton(self, state: Any) -> Any:
        return {
            "registered_solvers": tuple(sorted(self.solver_ids)),
            "solver_registry_hash": self.solver_registry_hash,
            "corpus_digest": self.corpus.digest,
            "terminalizer_id": TERMINALIZER_ID,
        }

    def validate_packet(
        self,
        envelope: PacketEnvelopeV2,
        native_initial_state: Any,
    ) -> bool:
        expected_payload = {
            "frozen_solver_registry": self.solver_ids,
            "solver_registry_hash": self.solver_registry_hash,
            "training_corpus_digest": self.corpus.digest,
            "held_out_corpus_digest": self.held_out_corpus_digest,
            "terminalizer_id": TERMINALIZER_ID,
            "baseline_policy": self.baseline.policy,
            "target_score": {
                "correct_terminal_count": self.target.correct_terminal_count,
                "false_terminal_count": self.target.false_terminal_count,
                "total_attempts": self.target.total_attempts,
            },
        }
        expected_constraints = (
            "preserve frozen solver registry",
            "do not reduce externally labeled correct terminals",
            "do not increase false terminal proposals",
            "minimize matched-budget proposal attempts",
        )
        return (
            tuple(native_initial_state) == self.baseline.policy
            and envelope.carrier_id == "routing-policy-v1"
            and envelope.constraints == expected_constraints
            and envelope.payload == freeze(expected_payload)
            and envelope.source_digest
            == domain_digest("omega.oesos.policy-source.v1", expected_payload)
        )

    def project(self, state: Any) -> ProjectionReceipt:
        policy = self.meaning(state)
        obstructions: list[Obstruction] = []
        if len(policy) != len(set(policy)):
            obstructions.append(
                Obstruction(
                    "policy:duplicate-solver",
                    1.0,
                    "routing policy repeats a solver id",
                    closure_failure=True,
                )
            )
        if set(policy) != set(self.solver_ids):
            obstructions.append(
                Obstruction(
                    "policy:unknown-or-missing-solver",
                    1.0,
                    "routing policy does not preserve the frozen registry",
                    closure_failure=True,
                )
            )
        if not obstructions:
            score = evaluate_policy(self.solvers, policy, self.corpus)
            solved_regression = (
                self.baseline.correct_terminal_count - score.correct_terminal_count
            )
            if solved_regression > 0:
                obstructions.append(
                    Obstruction(
                        "policy:solved-regression",
                        float(solved_regression),
                        "candidate policy solves fewer frozen training packets",
                        closure_failure=True,
                    )
                )
            false_terminal_growth = (
                score.false_terminal_count - self.baseline.false_terminal_count
            )
            if false_terminal_growth > 0:
                obstructions.append(
                    Obstruction(
                        "policy:false-terminal-growth",
                        float(false_terminal_growth),
                        "candidate policy increases false terminal proposals",
                        closure_failure=True,
                    )
                )
            attempt_excess = score.total_attempts - self.target.total_attempts
            if attempt_excess > 0:
                obstructions.append(
                    Obstruction(
                        "policy:attempt-excess",
                        float(attempt_excess),
                        "candidate policy uses more proposals than the best observed policy",
                    )
                )
        return ProjectionReceipt(
            projector_id=self.projector_id,
            state_hash=domain_digest("omega.oesos.state.v1", policy),
            obstructions=tuple(obstructions),
            witness=f"matched-budget-corpus:{self.corpus.digest}",
        )

    def verify_retraction(
        self,
        solver_id: str,
        before_state: Any,
        after_state: Any,
    ) -> bool:
        return (
            solver_id == "routing-policy-exhaustive-search"
            and tuple(after_state) == self.target.policy
            and tuple(before_state) != tuple(after_state)
        )
