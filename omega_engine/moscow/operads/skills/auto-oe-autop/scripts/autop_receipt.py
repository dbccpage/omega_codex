from __future__ import annotations

import argparse
import datetime
import json
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from .orchestrate_autop_support import (
    ANTI_PATTERN_MARKERS,
    REQUIRED_ANTI_PATTERN_SKILL,
    _anti_pattern_command,
    _scan_root_for,
    discover_anti_pattern_skills,
    execute_stage_0,
    execute_stage_1,
    execute_stage_2,
    execute_stage_3,
    execute_stage_4,
    execute_stage_5,
    execute_stage_6,
    execute_stage_7,
    execute_stage_8,
    find_repo_root,
    invoke_anti_pattern_skills,
    main,
    post_run_handoff,
    run_anti_pattern_lint_on_changed,
    run_autop,
    run_cmd,
)
from .autop_stage_result import AutopStageResult


@dataclass
class AutopReceipt:
    autop_id: str
    timestamp_utc: str
    authority_effect: str
    overall_status: str
    source_receipt: Optional[str] = None
    stages: List[AutopStageResult] = field(default_factory=list)
    nonclaims: List[str] = field(
        default_factory=lambda: [
            "AuthorityEffect: None",
            "Automatic admission is not mathematical proof",
            "Knowledge parity does not imply system completion",
        ]
    )
