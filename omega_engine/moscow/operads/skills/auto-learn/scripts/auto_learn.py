from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[6]))
    __package__ = "omega_engine.moscow.operads.skills.auto-learn.scripts"
"Auto Learn: recall lessons, apply smallest high-confidence correction, and re-check diff.\n\nAuthorityEffect: None.\n\nConnects `remediation_suggestions` from `auto-anti-pattern-lint` or AutoP handoffs into\nan automated, fail-closed repair step that applies the smallest high-confidence correction\nand verifies the resulting file diff.\n"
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
from .auto_learn_support import find_repo_root
from .correction_outcome import CorrectionOutcome
from .file_repair_receipt import FileRepairReceipt
from .auto_learn_repair_report import AutoLearnRepairReport
from .auto_learn_support import repair_ap_md_058
from .auto_learn_support import extract_mypy_error_codes
from .auto_learn_support import repair_ap_py_001
from .auto_learn_support import apply_high_confidence_fix
from .auto_learn_support import repair_file
from .auto_learn_support import extract_remediation_suggestions
from .auto_learn_support import discover_suggestions_from_repo
from .auto_learn_support import discover_suggestions_for_files
from .auto_learn_support import execute_auto_learn_repair
from .auto_learn_support import main

if __name__ == "__main__":
    sys.exit(main())
