from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text

from ...domain.immune_evidence_refusal import ImmuneEvidenceRefusal
