from __future__ import annotations

import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence
from .judge_suite_export_support import (
    PINNED_CLASSIFIER_DIGEST,
    export_judge_suite,
    reclassify_harvest,
    verify_am_fsp_4_orbit_sum,
)


@dataclass(frozen=True, slots=True)
class HarvestRowV2:
    """Row schema v2 for antimorphism harvest."""

    task_id: str
    probe_id: str
    domain_id: str
    model: str
    mode: str
    raw_response: str
    disposition: str
    confirmed: bool
    classifier_digest: str
    billed_cost_micro_usd: int | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.mode not in ("live", "scripted", "replay"):
            raise ValueError(f"Invalid mode: {self.mode}")
        if self.authority_effect != "None":
            raise ValueError(f"authority_effect must be 'None', got {self.authority_effect}")
