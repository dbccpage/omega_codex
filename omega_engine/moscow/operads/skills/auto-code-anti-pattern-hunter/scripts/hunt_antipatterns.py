from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[6]))
    __package__ = "omega_engine.moscow.operads.skills.auto-code-anti-pattern-hunter.scripts"
"\nhunt_antipatterns.py — Automated Anti-Pattern & Healthy Pattern Hunter\n\nScans Python, Rust, SQL, and Lean 4 files for registered anti-pattern signatures\nfrom .agents/patterns/ and certifies dual healthy pattern adherence.\n\nAuthorityEffect: None.\n"
import argparse
import datetime
import io
import json
import re
import sys
import tokenize
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional
from .pattern_finding import PatternFinding
from .scan_receipt import ScanReceipt
from .hunt_antipatterns_support import find_repo_root
from .hunt_antipatterns_support import FROZEN_OR_IGNORED_DIRS
from .hunt_antipatterns_support import scan_file
from .hunt_antipatterns_support import run_hunter
from .hunt_antipatterns_support import main

if __name__ == "__main__":
    main()
