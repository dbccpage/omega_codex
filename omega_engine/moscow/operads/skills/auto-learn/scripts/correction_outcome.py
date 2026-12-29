from __future__ import annotations

import argparse
import difflib
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from .auto_learn_support import (
    apply_high_confidence_fix,
    discover_suggestions_for_files,
    discover_suggestions_from_repo,
    execute_auto_learn_repair,
    extract_mypy_error_codes,
    extract_remediation_suggestions,
    find_repo_root,
    main,
    repair_ap_md_058,
    repair_ap_py_001,
    repair_file,
)


@dataclass
class CorrectionOutcome:
    file: str
    line: int
    anti_pattern_id: str
    dual_healthy_pattern: str
    confidence: str
    status: str
    diff_snippet: str = ""
    remediation_advice: str = ""
    error: Optional[str] = None
