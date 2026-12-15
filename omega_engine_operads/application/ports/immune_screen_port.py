from __future__ import annotations

"Port through which OEWAS consumes the Epistemic Immune System (OEEIS).\n\nOEEIS owns the danger gate, the thymus and the allosteric gate. OEWAS's domain\ndoes not import them; the application layer asks this port with the records\ndefined here, which OEWAS owns, and receives an `ImmuneVerdict`. The adapter\nthat implements the port lives in `infrastructure/immune/`.\n\nEvery danger verdict is checked for independence: the caller must name the\ndetector that produced the matches (`DetectorIdentity`), and a Signal 2 that is\nnot independent of it is refused with `ImmuneEvidenceRefusal`\n(`TWO_SIGNAL_COLLAPSE` and related codes). There is no unchecked path.\n"
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES
from .immune_screen_port_support import _text
from .immune_screen_port_support import _count
from .immune_evidence_refusal import ImmuneEvidenceRefusal
from .detector_match import DetectorMatch
from .host_danger_observation import HostDangerObservation
from .detector_identity import DetectorIdentity
from .sensor_reading import SensorReading
from .immune_verdict import ImmuneVerdict
from .immune_screen_port_immune_screen_port import ImmuneScreenPort
from .immune_screen_port_support import _EXPORTS as __all__
