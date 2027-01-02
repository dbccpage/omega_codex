from __future__ import annotations

from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from .fidelity import HostOracleContext, WholeRunBudget, sha256_hex
from .llm_common import _require_exact_fraction, _require_exact_int
from .operad_pipe import TypedOp

# ============================================================================
# SEAM 1: Sampling Parameters (Temperature / Top-p / Seed / N-Sample Selection)
# ============================================================================

SELECTION_RULES = frozenset({'greedy_first', 'majority_vote', 'certificate_first'})


@dataclass(frozen=True)
class SamplingConfigV1:
    """Typed sampling parameter configuration with exact rational bounds."""

    temperature: Fraction = Fraction(0)
    top_p: Fraction = Fraction(1)
    n_samples: int = 1
    seed: int = 0
    selection_rule: str = 'certificate_first'

    def __post_init__(self) -> None:
        temp = _require_exact_fraction(self.temperature, 'temperature')
        top_p = _require_exact_fraction(self.top_p, 'top_p')
        n_samples = _require_exact_int(self.n_samples, 'n_samples')
        seed = _require_exact_int(self.seed, 'seed')
        if not (Fraction(0) <= temp <= Fraction(2)):
            raise ValueError('BOUNDED_TEMPERATURE_REQUIRED: temperature must be in [0, 2]')
        if not (Fraction(0) < top_p <= Fraction(1)):
            raise ValueError('BOUNDED_TOP_P_REQUIRED: top_p must be in (0, 1]')
        if not (1 <= n_samples <= 16):
            raise ValueError('BOUNDED_N_SAMPLES_REQUIRED: n_samples must be in [1, 16]')
        if seed < 0:
            raise ValueError('NONNEGATIVE_SEED_REQUIRED')
        if self.selection_rule not in SELECTION_RULES:
            raise ValueError(f'UNKNOWN_SELECTION_RULE: {self.selection_rule!r}')
        object.__setattr__(self, 'temperature', temp)
        object.__setattr__(self, 'top_p', top_p)

    @property
    def has_redundant_zero_temp_replicates(self) -> bool:
        return self.temperature == Fraction(0) and self.n_samples > 1

    @property
    def effective_draws(self) -> int:
        """At T=0 deterministic decoding, replicate draws collapse to 1 unique draw."""
        return 1 if self.temperature == Fraction(0) else self.n_samples

    def as_typed_ops(self, prompt_digest: str, checker_id: str = 'host.exact_oracle') -> list[TypedOp]:
        """Represent the sampling configuration as an operadic pipeline for trace quotienting."""
        ops = [
            TypedOp(
                op_id=f'sample:t={self.temperature}:k=0',
                input_colour='Contract',
                output_colour='Code',
                kind='generate',
                prompt_digest=f'{prompt_digest}:t={self.temperature}:top_p={self.top_p}',
            )
        ]
        if self.selection_rule == 'certificate_first':
            ops.append(
                TypedOp(
                    op_id='check:certificate_first',
                    input_colour='Code',
                    output_colour='Code',
                    kind='check',
                    checker_id=checker_id,
                )
            )
        return ops


@dataclass(frozen=True)
class SamplingSeamOutcomeV1:
    """Outcome of running a sampling configuration under WholeRunBudget + HostOracleContext."""

    config: SamplingConfigV1
    selected_reply: str | None
    selected_index: int | None
    status: str  # 'HOST_CERTIFIED', 'DELIVERED_UNCERTIFIED', 'NO_CERTIFIED_SAMPLE', 'BUDGET_REFUSED'
    draws_executed: int
    certified_draw_indices: tuple[int, ...]
    majority_reply: str | None
    majority_is_certified: bool
    budget_summary: dict[str, Any]
    authority_effect: str = 'None'


def evaluate_sampling_seam(
    config: SamplingConfigV1,
    *,
    task_id: str,
    prompt_text: str,
    sampler: Callable[[int, Fraction, int], tuple[str, int, int, int]],
    host_checker: Callable[[str], HostOracleContext],
    cap_microusd: int = 100_000,
) -> SamplingSeamOutcomeV1:
    """Execute ``config`` where every draw is billed to one ``WholeRunBudget`` before checking.

    ``sampler(draw_idx, temperature, draw_seed)`` returns
    ``(reply_text, actual_microusd, input_tokens, output_tokens)``.
    """
    prompt_digest = sha256_hex(prompt_text)
    budget = WholeRunBudget(f'seam1:{task_id}:{config.selection_rule}', prompt_digest, cap_microusd=cap_microusd)
    replies: list[str] = []
    oracles: list[HostOracleContext] = []
    certified_indices: list[int] = []
    try:
        for idx in range(config.n_samples):
            draw_seed = config.seed if config.temperature == Fraction(0) else config.seed + idx
            req_digest = sha256_hex(f'{prompt_digest}:{idx}:{config.temperature}:{draw_seed}')
            reply_text, microusd, in_tok, out_tok = sampler(idx, config.temperature, draw_seed)
            quote = max(microusd, 1)
            if not budget.charge(f'draw:{idx}', req_digest, quote, microusd, in_tok, out_tok):
                return SamplingSeamOutcomeV1(
                    config=config,
                    selected_reply=None,
                    selected_index=None,
                    status='BUDGET_REFUSED',
                    draws_executed=idx,
                    certified_draw_indices=tuple(certified_indices),
                    majority_reply=None,
                    majority_is_certified=False,
                    budget_summary=budget.summary(),
                )
            replies.append(reply_text)
            oracle = host_checker(reply_text)
            oracles.append(oracle)
            if oracle.final_output_certified:
                certified_indices.append(idx)

        counts = Counter(replies)
        majority_reply = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[0][0] if counts else None
        majority_certified = any(
            replies[i] == majority_reply and oracles[i].final_output_certified for i in range(len(replies))
        )

        if config.selection_rule == 'greedy_first':
            chosen_idx = 0
            status = 'HOST_CERTIFIED' if oracles[0].final_output_certified else 'DELIVERED_UNCERTIFIED'
            return SamplingSeamOutcomeV1(
                config=config,
                selected_reply=replies[0],
                selected_index=chosen_idx,
                status=status,
                draws_executed=len(replies),
                certified_draw_indices=tuple(certified_indices),
                majority_reply=majority_reply,
                majority_is_certified=majority_certified,
                budget_summary=budget.summary(),
            )

        if config.selection_rule == 'majority_vote':
            chosen_idx = replies.index(majority_reply) if majority_reply is not None else None
            status = 'HOST_CERTIFIED' if majority_certified else 'DELIVERED_UNCERTIFIED'
            return SamplingSeamOutcomeV1(
                config=config,
                selected_reply=majority_reply,
                selected_index=chosen_idx,
                status=status,
                draws_executed=len(replies),
                certified_draw_indices=tuple(certified_indices),
                majority_reply=majority_reply,
                majority_is_certified=majority_certified,
                budget_summary=budget.summary(),
            )

        # certificate_first: only an independently certified draw may be delivered
        if certified_indices:
            first_ok = certified_indices[0]
            return SamplingSeamOutcomeV1(
                config=config,
                selected_reply=replies[first_ok],
                selected_index=first_ok,
                status='HOST_CERTIFIED',
                draws_executed=len(replies),
                certified_draw_indices=tuple(certified_indices),
                majority_reply=majority_reply,
                majority_is_certified=majority_certified,
                budget_summary=budget.summary(),
            )
        return SamplingSeamOutcomeV1(
            config=config,
            selected_reply=None,
            selected_index=None,
            status='NO_CERTIFIED_SAMPLE',
            draws_executed=len(replies),
            certified_draw_indices=(),
            majority_reply=majority_reply,
            majority_is_certified=majority_certified,
            budget_summary=budget.summary(),
        )
    finally:
        budget.close()


