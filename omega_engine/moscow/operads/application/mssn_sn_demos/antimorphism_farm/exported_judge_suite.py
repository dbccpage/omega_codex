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
from .harvest_row_v2 import HarvestRowV2


@dataclass(frozen=True, slots=True)
class ExportedJudgeSuite:
    """Sealed public/hidden judge suite bundle with commit-reveal digest."""

    public_suite: tuple[HarvestRowV2, ...]
    hidden_suite: tuple[HarvestRowV2, ...]
    hidden_commitment_sha256: str
    total_live_rows: int
    deduplicated_rows: int
    authority_effect: str = "None"
