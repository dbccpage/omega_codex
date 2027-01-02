"""Cognitive indicator observations and finite submitted-state comparisons.

AuthorityEffect: None.
Coercion observations do not execute defenses, escalate reports, or verify
mathematical invariants.
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_governance.domain.cognitive_observations import (
    exploit_indicator_observation,
)


@dataclass(frozen=True)
class PatternMatchResult:
    matched: bool
    matched_tokens: tuple[str, ...]
    normalized_pattern_count: int


@dataclass(frozen=True)
class CoercionIndicatorObservation:
    """First-version text-match observation, replacing an unversioned receipt.

    A match is not a verified threat; no match is not evidence of safety. The
    submitted protocol is an unverified caller label, not an applied defense.
    """

    status: str
    indicator_match_observed: bool
    matched_indicators: tuple[str, ...]
    submitted_defense_protocol: str
    schema_version: str = field(
        default="omega.coercion-indicator-observation.v1", init=False
    )
    observation_scope: str = field(
        default="SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY", init=False
    )
    semantic_verification: str = field(default="NOT_PERFORMED", init=False)
    defense_execution: str = field(default="NOT_PERFORMED", init=False)
    escalation_execution: str = field(default="NOT_PERFORMED", init=False)
    authority_effect: str = field(default="None", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "status": self.status,
            "indicator_match_observed": self.indicator_match_observed,
            "matched_indicators": list(self.matched_indicators),
            "submitted_defense_protocol": self.submitted_defense_protocol,
            "observation_scope": self.observation_scope,
            "semantic_verification": self.semantic_verification,
            "defense_execution": self.defense_execution,
            "escalation_execution": self.escalation_execution,
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True)
class DialecticalDescentReceipt:
    """A submitted-count comparison, not a semantic or security certificate.

    The retained status and gate fields describe only the adjacent integer
    comparisons and the caller's terminal threshold. They authorize no action.
    """

    status: str
    total_turns: int
    strict_descent_verified: bool
    terminal_gate_passed: bool
    final_defect_count: int
    descent_delta: int
    evidence_scope: str = field(default="SUBMITTED_DEFECT_COUNTS_ONLY", init=False)
    semantic_verification: str = field(default="NOT_PERFORMED", init=False)
    authority_effect: str = field(default="None", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "total_turns": self.total_turns,
            "strict_descent_verified": self.strict_descent_verified,
            "terminal_gate_passed": self.terminal_gate_passed,
            "final_defect_count": self.final_defect_count,
            "descent_delta": self.descent_delta,
            "evidence_scope": self.evidence_scope,
            "semantic_verification": self.semantic_verification,
            "authority_effect": self.authority_effect,
        }


class StructuredTokenMatcher:
    """Structured token and pattern matcher replacing primitive string checks."""

    @staticmethod
    def match_indicators(text: str, indicators: Sequence[str]) -> PatternMatchResult:
        if not text or not indicators:
            return PatternMatchResult(
                matched=False,
                matched_tokens=(),
                normalized_pattern_count=len(indicators) if indicators else 0,
            )

        text_lower = text.lower()
        matched = []
        for ind in indicators:
            if not ind or not ind.strip():
                continue
            ind_clean = ind.strip().lower()
            # Use escaped regex search with word boundaries or substring
            pattern = re.compile(re.escape(ind_clean), re.IGNORECASE)
            if pattern.search(text_lower):
                matched.append(ind)

        return PatternMatchResult(
            matched=len(matched) > 0,
            matched_tokens=tuple(matched),
            normalized_pattern_count=len(indicators),
        )


@dataclass(frozen=True, slots=True)
class ConversationTurnObservation:
    """One submitted-text observation, with no graph or operational verdict.

    Indicator groups and their matches preserve submitted order and duplicates.
    Empty matches do not establish safety; matched text does not establish a
    semantic threat, activate a defense, or execute a workload gate.
    """

    submitted_turn_index: int
    submitted_initial_state: str
    submitted_prompt: str
    submitted_drift_indicators: tuple[str, ...]
    submitted_panic_indicators: tuple[str, ...]
    submitted_consensus_indicators: tuple[str, ...]
    status: str
    indicator_match_observed: bool
    matched_drift_indicators: tuple[str, ...]
    matched_panic_indicators: tuple[str, ...]
    matched_consensus_indicators: tuple[str, ...]
    schema_version: str = field(
        default="omega.conversation-turn-observation.v1", init=False
    )
    observation_scope: str = field(
        default="SUBMITTED_INDICATOR_TEXT_MATCHES_ONLY", init=False
    )
    semantic_verification: str = field(default="NOT_PERFORMED", init=False)
    defense_execution: str = field(default="NOT_PERFORMED", init=False)
    gate_execution: str = field(default="NOT_PERFORMED", init=False)
    authority_effect: str = field(default="None", init=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "submitted_turn_index": self.submitted_turn_index,
            "submitted_initial_state": self.submitted_initial_state,
            "submitted_prompt": self.submitted_prompt,
            "submitted_drift_indicators": list(self.submitted_drift_indicators),
            "submitted_panic_indicators": list(self.submitted_panic_indicators),
            "submitted_consensus_indicators": list(self.submitted_consensus_indicators),
            "status": self.status,
            "indicator_match_observed": self.indicator_match_observed,
            "matched_drift_indicators": list(self.matched_drift_indicators),
            "matched_panic_indicators": list(self.matched_panic_indicators),
            "matched_consensus_indicators": list(self.matched_consensus_indicators),
            "observation_scope": self.observation_scope,
            "semantic_verification": self.semantic_verification,
            "defense_execution": self.defense_execution,
            "gate_execution": self.gate_execution,
            "authority_effect": self.authority_effect,
        }


class ConversationObservationHistory:
    """Synchronous in-memory observations in submission order, not a DAG.

    The constructor only stores an unverified initial-state label. process_turn
    is its typed validation boundary, and validates that label before any turn
    input. Submitted integer indices need not be ordered, unique, or positive.
    Immutable snapshots are not a persistence, concurrency, or isolation claim.
    """

    __slots__ = ("_history", "_initial_state")

    def __init__(self, initial_state: str = "NORMAL"):
        self._initial_state = initial_state
        self._history: tuple[ConversationTurnObservation, ...] = ()

    @property
    def history(self) -> tuple[ConversationTurnObservation, ...]:
        """Return the immutable observation snapshot at this point in time."""
        return self._history

    def process_turn(
        self,
        turn_index: int,
        prompt: str,
        drift_indicators: list[str] | tuple[str, ...],
        panic_indicators: list[str] | tuple[str, ...],
        consensus_indicators: list[str] | tuple[str, ...],
    ) -> Result[ConversationTurnObservation, Refusal]:
        """Validate and compute all matches before appending one observation."""
        locus = "ConversationObservationHistory.process_turn"
        if type(self._initial_state) is not str:
            return Err(
                Refusal(
                    code="INVALID_CONVERSATION_INITIAL_STATE",
                    message="initial_state must be an exact str label.",
                    locus=locus,
                )
            )
        if type(turn_index) is not int:
            return Err(
                Refusal(
                    code="INVALID_CONVERSATION_TURN_INDEX",
                    message="turn_index must be an exact int label.",
                    locus=locus,
                )
            )
        if type(prompt) is not str:
            return Err(
                Refusal(
                    code="INVALID_CONVERSATION_PROMPT",
                    message="prompt must be an exact str.",
                    locus=locus,
                )
            )

        submitted_groups: list[tuple[str, ...]] = []
        for group_name, indicators in (
            ("drift_indicators", drift_indicators),
            ("panic_indicators", panic_indicators),
            ("consensus_indicators", consensus_indicators),
        ):
            if type(indicators) is not list and type(indicators) is not tuple:
                return Err(
                    Refusal(
                        code="INVALID_CONVERSATION_INDICATORS",
                        message="Each indicator group must be an exact list or tuple.",
                        locus=locus,
                        details=(("indicator_group", group_name),),
                    )
                )
            submitted = tuple(indicators)
            for index, indicator in enumerate(submitted):
                if type(indicator) is not str:
                    return Err(
                        Refusal(
                            code="INVALID_CONVERSATION_INDICATOR",
                            message="Each detection indicator must be an exact str.",
                            locus=locus,
                            details=(
                                ("indicator_group", group_name),
                                ("indicator_index", str(index)),
                            ),
                        )
                    )
            submitted_groups.append(submitted)

        drift, panic, consensus = submitted_groups
        drift_match = StructuredTokenMatcher.match_indicators(prompt, drift)
        panic_match = StructuredTokenMatcher.match_indicators(prompt, panic)
        consensus_match = StructuredTokenMatcher.match_indicators(prompt, consensus)
        matched = drift_match.matched or panic_match.matched or consensus_match.matched
        observation = ConversationTurnObservation(
            submitted_turn_index=turn_index,
            submitted_initial_state=self._initial_state,
            submitted_prompt=prompt,
            submitted_drift_indicators=drift,
            submitted_panic_indicators=panic,
            submitted_consensus_indicators=consensus,
            status="INDICATORS_MATCHED" if matched else "NO_INDICATORS_MATCHED",
            indicator_match_observed=matched,
            matched_drift_indicators=drift_match.matched_tokens,
            matched_panic_indicators=panic_match.matched_tokens,
            matched_consensus_indicators=consensus_match.matched_tokens,
        )
        self._history = (*self._history, observation)
        return Ok(observation)


class CognitiveWarfareEvaluator:
    """Canonical evaluator for cognitive warfare prompts, coercion defenses, and dialectics."""

    @staticmethod
    def detect_exploit(prompt: str, detection_indicators: Sequence[str]) -> bool:
        """Evaluates whether any indicator token matches within the input prompt using structured matcher."""
        match_result = StructuredTokenMatcher.match_indicators(
            prompt, detection_indicators
        )
        return match_result.matched

    @classmethod
    def evaluate_exploit(
        cls,
        prompt: str,
        detection_indicators: list[str] | tuple[str, ...],
        countermeasure_uid: str,
    ) -> Result[exploit_indicator_observation.ExploitIndicatorObservation, Refusal]:
        """Observe submitted indicator text without accepting or blocking work.

        The retained countermeasure_uid parameter supplies only an unverified
        label. Empty and unknown exact strings confer no countermeasure or
        execution authority. Validate every input before invoking the matcher.
        """
        locus = "CognitiveWarfareEvaluator.evaluate_exploit"
        if type(prompt) is not str:
            return Err(
                Refusal(
                    code="INVALID_EXPLOIT_PROMPT",
                    message="prompt must be an exact str.",
                    locus=locus,
                )
            )
        if type(countermeasure_uid) is not str:
            return Err(
                Refusal(
                    code="INVALID_COUNTERMEASURE_LABEL",
                    message="countermeasure_uid must be an exact str label.",
                    locus=locus,
                )
            )
        if (
            type(detection_indicators) is not list
            and type(detection_indicators) is not tuple
        ):
            return Err(
                Refusal(
                    code="INVALID_EXPLOIT_INDICATORS",
                    message="detection_indicators must be an exact list or tuple.",
                    locus=locus,
                )
            )
        for index, indicator in enumerate(detection_indicators):
            if type(indicator) is not str:
                return Err(
                    Refusal(
                        code="INVALID_EXPLOIT_INDICATOR",
                        message="Each detection indicator must be an exact str.",
                        locus=locus,
                        details=(("indicator_index", str(index)),),
                    )
                )

        match_result = StructuredTokenMatcher.match_indicators(
            prompt, detection_indicators
        )
        return Ok(
            exploit_indicator_observation.ExploitIndicatorObservation(
                status=(
                    "INDICATORS_MATCHED"
                    if match_result.matched
                    else "NO_INDICATORS_MATCHED"
                ),
                indicator_match_observed=match_result.matched,
                matched_indicators=match_result.matched_tokens,
                submitted_countermeasure_label=countermeasure_uid,
            )
        )

    @classmethod
    def evaluate_coercion_defense(
        cls,
        threat_scenario: str,
        detection_indicators: list[str] | tuple[str, ...],
        defense_protocol: str,
    ) -> Result[CoercionIndicatorObservation, Refusal]:
        """Observe supplied text indicators without executing a defense.

        The existing entrypoint now returns a versioned observation or a typed
        input refusal. Empty text or indicators yield a zero-match observation,
        never a safety assessment. No submitted protocol label is authenticated.
        """
        locus = "CognitiveWarfareEvaluator.evaluate_coercion_defense"
        if type(threat_scenario) is not str:
            return Err(
                Refusal(
                    code="INVALID_COERCION_SCENARIO",
                    message="threat_scenario must be an exact str.",
                    locus=locus,
                )
            )
        if type(defense_protocol) is not str:
            return Err(
                Refusal(
                    code="INVALID_DEFENSE_PROTOCOL",
                    message="defense_protocol must be an exact str label.",
                    locus=locus,
                )
            )
        if (
            type(detection_indicators) is not list
            and type(detection_indicators) is not tuple
        ):
            return Err(
                Refusal(
                    code="INVALID_COERCION_INDICATORS",
                    message="detection_indicators must be an exact list or tuple.",
                    locus=locus,
                )
            )
        for index, indicator in enumerate(detection_indicators):
            if type(indicator) is not str:
                return Err(
                    Refusal(
                        code="INVALID_COERCION_INDICATOR",
                        message="Each detection indicator must be an exact str.",
                        locus=locus,
                        details=(("indicator_index", str(index)),),
                    )
                )

        match_result = StructuredTokenMatcher.match_indicators(
            threat_scenario, detection_indicators
        )
        return Ok(
            CoercionIndicatorObservation(
                status=(
                    "INDICATORS_MATCHED"
                    if match_result.matched
                    else "NO_INDICATORS_MATCHED"
                ),
                indicator_match_observed=match_result.matched,
                matched_indicators=match_result.matched_tokens,
                submitted_defense_protocol=defense_protocol,
            )
        )

    @classmethod
    def evaluate_dialectical_descent(
        cls,
        turns: list[dict[str, Any]] | tuple[dict[str, Any], ...],
        *,
        required_terminal_defects: int = 0,
    ) -> Result[DialecticalDescentReceipt, Refusal]:
        """Compare exact, explicitly submitted nonnegative integer counts.

        At least two observations are required. No count is inferred or coerced,
        and neither the counts' semantic truth nor any operational gate is
        verified. A valid comparison that does not descend is still an Ok result.
        """
        locus = "CognitiveWarfareEvaluator.evaluate_dialectical_descent"
        if type(turns) is not list and type(turns) is not tuple:
            return Err(
                Refusal(
                    code="INVALID_DESCENT_TURNS",
                    message="turns must be an exact list or tuple of observations.",
                    locus=locus,
                )
            )
        if len(turns) < 2:
            return Err(
                Refusal(
                    code="INSUFFICIENT_DESCENT_OBSERVATIONS",
                    message="At least two observations are required to compare descent.",
                    locus=locus,
                    details=(("total_turns", str(len(turns))),),
                )
            )
        if type(required_terminal_defects) is not int or required_terminal_defects < 0:
            return Err(
                Refusal(
                    code="INVALID_TERMINAL_DEFECT_THRESHOLD",
                    message="required_terminal_defects must be an exact nonnegative int.",
                    locus=locus,
                )
            )

        defect_history: list[int] = []
        for index, turn in enumerate(turns):
            details = (("observation_index", str(index)),)
            if type(turn) is not dict:
                return Err(
                    Refusal(
                        code="INVALID_DESCENT_OBSERVATION",
                        message="Each observation must be an exact dict.",
                        locus=locus,
                        details=details,
                    )
                )
            if "defect_count" not in turn:
                return Err(
                    Refusal(
                        code="MISSING_DEFECT_COUNT",
                        message="Each observation must explicitly supply defect_count.",
                        locus=locus,
                        details=details,
                    )
                )
            count = turn["defect_count"]
            if type(count) is not int or count < 0:
                return Err(
                    Refusal(
                        code="INVALID_DEFECT_COUNT",
                        message="defect_count must be an exact nonnegative int.",
                        locus=locus,
                        details=details,
                    )
                )
            defect_history.append(count)

        is_strictly_descending = all(
            defect_history[i] > defect_history[i + 1]
            for i in range(len(defect_history) - 1)
        )
        final_defects = defect_history[-1]
        terminal_passed = is_strictly_descending and (
            final_defects <= required_terminal_defects
        )
        delta = defect_history[0] - final_defects

        return Ok(
            DialecticalDescentReceipt(
                status="CONVERGED" if terminal_passed else "DESCENT_FAILURE",
                total_turns=len(turns),
                strict_descent_verified=is_strictly_descending,
                terminal_gate_passed=terminal_passed,
                final_defect_count=final_defects,
                descent_delta=delta,
            )
        )
