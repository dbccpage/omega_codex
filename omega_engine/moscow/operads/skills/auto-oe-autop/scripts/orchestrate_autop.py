from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[6]))
    __package__ = "omega_engine.moscow.operads.skills.auto-oe-autop.scripts"
"\norchestrate_autop.py — Autonomous Omega Engine Meta-Pipeline (AutoP) Runner\n\nDefault/post-run: return a read-only current-IDE auto-learn handoff.\nExplicit --maintenance: execute AutoP stages 0–8 in strict sequential order:\n  Stage 0: Process review/audit input receipt (AuthorityEffect: None)\n  Stage 1: Episode compilation & candidate intake into runs/skill_compiler/episodes/\n  Stage 2: Knowledge parity check & 6-host packaging parity gate\n  Stage 3: Skill budget gate (max 300 lines / 20480 bytes)\n  Stage 4: Multi-host skill census & retinue verification\n  Stage 5: Skill compiler regression evals (eval_runner.py)\n  Stage 6: Ooutwire register audit & candidate proposal emission\n  Stage 7: Auto-docs session documentation synthesis & comment slop audit\n  Stage 8: Governance digest, then hash-checked apply of checked-in repairs\n\nAuthorityEffect: None.\n"
import argparse
import datetime
import json
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from .orchestrate_autop_support import find_repo_root
from .orchestrate_autop_support import run_cmd
from .autop_stage_result import AutopStageResult
from .autop_receipt import AutopReceipt
from .orchestrate_autop_support import execute_stage_0
from .orchestrate_autop_support import ANTI_PATTERN_MARKERS
from .orchestrate_autop_support import REQUIRED_ANTI_PATTERN_SKILL
from .orchestrate_autop_support import discover_anti_pattern_skills
from .orchestrate_autop_support import _scan_root_for
from .orchestrate_autop_support import _anti_pattern_command
from .orchestrate_autop_support import invoke_anti_pattern_skills
from .orchestrate_autop_support import execute_stage_1
from .orchestrate_autop_support import execute_stage_2
from .orchestrate_autop_support import execute_stage_3
from .orchestrate_autop_support import execute_stage_4
from .orchestrate_autop_support import execute_stage_5
from .orchestrate_autop_support import execute_stage_6
from .orchestrate_autop_support import execute_stage_7
from .orchestrate_autop_support import execute_stage_8
from .orchestrate_autop_support import run_autop
from .orchestrate_autop_support import run_anti_pattern_lint_on_changed
from .orchestrate_autop_support import post_run_handoff
from .orchestrate_autop_support import main

if __name__ == "__main__":
    main()
