"""Allosteric consensus: the decision type and defaults; Rust decides.

The gate is `omega_epistemic_immune_system::allostery`, reached through
`infrastructure.native_domain.NativeAllostericConsensusGate`. The Python
computation was retired after 28,803 cases matched it decision for decision
and refusal for refusal. What the gate decides is stated below.

What the gate decides. The input maps each sensor id to that sensor's exact
non-negative signal (`int` or `Fraction`; floats and booleans are refused).
Sensor ids are compared case-insensitively and each sensor counts once: a
list of values, or two ids that differ only in case, is refused, so one caller
cannot supply the whole quorum by repeating itself. The gate sums the
signals to S and computes the Hill response H(S) = S**n / (K**n + S**n) with an
integer coefficient n. It activates when H(S) >= t for a threshold 0 < t < 1
and at least one signal is positive.

Because H is strictly increasing in S, H(S) >= t holds exactly when
S**n * (1 - t) >= t * K**n. So the gate is a threshold on the sum of the
signals; the Hill form changes the reported response value, not which sums
activate. At the defaults (n = 2, K = 2, t = 1/2) it activates exactly when
S >= 2.

The quorum statement. A sum threshold alone does not require several sensors:
one sensor reporting a large enough value would activate it. The gate therefore
bounds every signal by a per-sensor cap c (default 1) and refuses any signal
above it. With every signal at most c, no set of fewer than `quorum_size`
distinct positive sensors can reach the threshold, where `quorum_size` is the least m
with H(m * c) >= t. At the defaults `quorum_size` is 2. With `per_sensor_cap`
set to None the gate is a plain sum threshold and makes no quorum claim
(`quorum_size` is None).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Sequence

from .value_objects import AllosteryRefusal, HillParameters

DEFAULT_PARAMETERS = HillParameters(hill_coefficient=2, half_maximal_constant=Fraction(2))
DEFAULT_ACTIVATION_THRESHOLD = Fraction(1, 2)
DEFAULT_PER_SENSOR_CAP = Fraction(1)


@dataclass(frozen=True, slots=True)
class AllostericDecision:
    """Exact-type decision emitted by the native allosteric consensus gate."""
    is_activated: bool
    hill_value: Fraction
    aggregate_signal: Fraction
    threshold: Fraction
    parameters: HillParameters
    rationale: str
    positive_sensors: int = 0
    quorum_size: int | None = None
    per_sensor_cap: Fraction | None = None

    def __post_init__(self) -> None:
        if type(self.is_activated) is not bool:
            raise TypeError("is_activated must be a boolean")
        for label in ("hill_value", "aggregate_signal", "threshold"):
            if type(getattr(self, label)) is not Fraction:
                raise TypeError(f"{label} must be a Fraction")
        if not 0 <= self.hill_value <= 1:
            raise ValueError(f"hill_value must be in [0, 1], got {self.hill_value}")
        if self.aggregate_signal < 0:
            raise ValueError("aggregate_signal must be non-negative")
        if not 0 < self.threshold < 1:
            raise ValueError("threshold must be in (0, 1)")
        if type(self.parameters) is not HillParameters:
            raise TypeError("parameters must be a HillParameters value object")
        if type(self.rationale) is not str or not self.rationale.strip():
            raise ValueError("rationale must be non-empty string")
        if type(self.positive_sensors) is not int or self.positive_sensors < 0:
            raise ValueError("positive_sensors must be a non-negative int")
        if self.quorum_size is not None and (type(self.quorum_size) is not int or self.quorum_size < 1):
            raise ValueError("quorum_size must be a positive int or None")
        if self.per_sensor_cap is not None and type(self.per_sensor_cap) is not Fraction:
            raise TypeError("per_sensor_cap must be a Fraction or None")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.is_activated is other.is_activated
            and self.hill_value == other.hill_value
            and self.aggregate_signal == other.aggregate_signal
            and self.threshold == other.threshold
            and self.parameters == other.parameters
            and self.rationale == other.rationale
            and self.positive_sensors == other.positive_sensors
            and self.quorum_size == other.quorum_size
            and self.per_sensor_cap == other.per_sensor_cap
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.is_activated,
            self.hill_value,
            self.aggregate_signal,
            self.threshold,
            self.parameters,
            self.rationale,
            self.positive_sensors,
            self.quorum_size,
            self.per_sensor_cap,
        ))


FORBIDDEN_SENSOR_OBSERVERS: frozenset[str] = frozenset({
    "MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"
})


def is_forbidden_sensor_observer(sensor_id: str) -> bool:
    """Return True if sensor_id contains any forbidden model/agent observer tokens.

    Checks case-insensitively whether any forbidden token (MODEL, LLM, AGENT,
    DETECTOR, MATCHER) occurs as a substring within the folded identifier.
    """
    if not isinstance(sensor_id, str):
        return True
    folded = sensor_id.strip().upper()
    return any(f in folded for f in FORBIDDEN_SENSOR_OBSERVERS)

SHA256_HEX_REGEX = re.compile(r"^sha256:[0-9a-f]{64}$")


@dataclass(frozen=True, slots=True)
class SensorReceiptV1:
    """Cryptographically bound receipt emitted by an independent sensor/verifier."""

    sensor_id: str
    recomputed_ok: bool
    candidate_artifact_sha256: str
    evidence_receipt_sha256: str

    def __post_init__(self) -> None:
        if not isinstance(self.sensor_id, str) or not self.sensor_id.strip():
            raise ValueError("sensor_id must be non-empty string")
        if not isinstance(self.recomputed_ok, bool):
            raise TypeError("recomputed_ok must be a bool")
        if not isinstance(self.candidate_artifact_sha256, str) or not SHA256_HEX_REGEX.match(
            self.candidate_artifact_sha256
        ):
            raise ValueError(
                f"candidate_artifact_sha256 must match sha256:<64 hex chars>, got {self.candidate_artifact_sha256!r}"
            )
        if not isinstance(self.evidence_receipt_sha256, str) or not SHA256_HEX_REGEX.match(
            self.evidence_receipt_sha256
        ):
            raise ValueError(
                f"evidence_receipt_sha256 must match sha256:<64 hex chars>, got {self.evidence_receipt_sha256!r}"
            )


class EvidenceBoundAllostery:
    """Allosteric consensus gate grounded in independently recomputed sensor receipts.

    Enforces that:
    1. Sensor receipts carry valid candidate_artifact_sha256 matching the target artifact digest.
    2. Sensors originate from distinct non-model observers (forbidden: MODEL, LLM, AGENT, DETECTOR, MATCHER).
    3. Duplicate sensor IDs are rejected.
    4. Only receipts with recomputed_ok == True accumulate Hill quorum weight.
    """

    def __init__(self, gate: Any) -> None:
        self.gate = gate

    def evaluate_receipts(
        self,
        target_artifact_sha256: str,
        receipts: Sequence[SensorReceiptV1],
    ) -> AllostericDecision:
        if not isinstance(target_artifact_sha256, str) or not SHA256_HEX_REGEX.match(
            target_artifact_sha256
        ):
            raise ValueError(
                f"target_artifact_sha256 must match sha256:<64 hex chars>, got {target_artifact_sha256!r}"
            )

        seen_sensors: set[str] = set()
        signals: dict[str, Fraction] = {}

        for receipt in receipts:
            if not isinstance(receipt, SensorReceiptV1):
                raise TypeError(f"expected SensorReceiptV1, got {type(receipt).__name__}")

            if is_forbidden_sensor_observer(receipt.sensor_id):
                raise AllosteryRefusal(
                    "INVALID_SENSOR_OBSERVER",
                    f"sensor_id {receipt.sensor_id!r} is a forbidden model observer",
                )

            folded = receipt.sensor_id.strip().upper()
            if folded in seen_sensors:
                raise AllosteryRefusal(
                    "DUPLICATE_SENSOR",
                    f"sensor {receipt.sensor_id!r} appears more than once",
                )
            seen_sensors.add(folded)

            if receipt.candidate_artifact_sha256 != target_artifact_sha256:
                raise AllosteryRefusal(
                    "ARTIFACT_BINDING_MISMATCH",
                    f"receipt candidate sha256 {receipt.candidate_artifact_sha256} does not match target {target_artifact_sha256}",
                )

            if receipt.recomputed_ok:
                signals[receipt.sensor_id] = Fraction(1)

        return self.gate.evaluate_quorum(signals)


__all__ = [
    "AllostericDecision",
    "DEFAULT_ACTIVATION_THRESHOLD",
    "DEFAULT_PARAMETERS",
    "DEFAULT_PER_SENSOR_CAP",
    "EvidenceBoundAllostery",
    "FORBIDDEN_SENSOR_OBSERVERS",
    "is_forbidden_sensor_observer",
    "SensorReceiptV1",
]
