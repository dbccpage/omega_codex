from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from ...domain.immune_evidence_refusal import ImmuneEvidenceRefusal
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


class ImmuneScreenPort(Protocol):
    """The three immune decisions OEWAS guards use."""

    def danger_verdict(
        self,
        matches: Sequence[DetectorMatch],
        danger: HostDangerObservation | None,
        *,
        detector: DetectorIdentity,
    ) -> Result[ImmuneVerdict, ImmuneEvidenceRefusal]:
        """Two-signal gate after the independence check."""
        ...

    def quorum_verdict(
        self, readings: Sequence[SensorReading]
    ) -> Result[ImmuneVerdict, ImmuneEvidenceRefusal]:
        """Allosteric gate over distinct sensors."""
        ...

    def trigger_tolerance_verdict(
        self, rule_id: str, phrases: Sequence[str]
    ) -> Result[ImmuneVerdict, ImmuneEvidenceRefusal]:
        """Thymus screen of literal trigger phrases against the self panel."""
        ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .detector_identity import DetectorIdentity
    from .detector_match import DetectorMatch
    from .host_danger_observation import HostDangerObservation
    from .immune_verdict import ImmuneVerdict
    from .sensor_reading import SensorReading
