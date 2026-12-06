"""The shipped auditor must accept this package and reject a broken copy."""

from __future__ import annotations

import copy
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from check_record import REFUSED_CONCLUSIONS, audit


def test_shipped_package_has_no_gaps() -> None:
    gaps = audit(ROOT)
    assert gaps == {
        "missing_files": [],
        "passes": [],
        "citations": [],
        "dual_use": [],
        "refused_in_applied": [],
        "arbiters": [],
        "pointers": [],
    }


def test_refused_conclusion_is_detected_when_inserted(tmp_path: Path) -> None:
    for name in (
        "plan_mathematical_account.md",
        "paper_safer_agentic_alignment.md",
        "paper_unmanaged_failure.md",
        "check_record.py",
    ):
        source = ROOT / name
        target = tmp_path / name
        target.write_text(source.read_text(encoding="utf-8"), encoding="utf-8")
    process = tmp_path / "process"
    process.mkdir()
    for path in (ROOT / "process").glob("*.md"):
        (process / path.name).write_text(path.read_text(encoding="utf-8"), encoding="utf-8")
    plan = tmp_path / "plan_mathematical_account.md"
    plan.write_text(
        plan.read_text(encoding="utf-8") + "\n" + REFUSED_CONCLUSIONS[0] + "\n",
        encoding="utf-8",
    )
    gaps = audit(tmp_path)
    assert REFUSED_CONCLUSIONS[0] in gaps["refused_in_applied"]
    untouched = copy.deepcopy(gaps)
    assert untouched["refused_in_applied"]
