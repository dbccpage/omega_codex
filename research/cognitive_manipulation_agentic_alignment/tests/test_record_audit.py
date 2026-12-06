"""The shipped auditor must accept this package and reject a broken copy."""

from __future__ import annotations

import sys
from pathlib import Path
from shutil import copytree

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
    package = tmp_path / "record"
    copytree(ROOT, package)
    plan = package / "plan_mathematical_account.md"
    plan.write_text(
        plan.read_text(encoding="utf-8") + "\n" + REFUSED_CONCLUSIONS[0] + "\n",
        encoding="utf-8",
    )
    gaps = audit(package)
    assert REFUSED_CONCLUSIONS[0] in gaps["refused_in_applied"]


def test_pass_under_a_second_filename_is_detected(tmp_path: Path) -> None:
    package = tmp_path / "record"
    copytree(ROOT, package)
    process = package / "process"
    (process / "pass_21.md").write_bytes((process / "pass_01.md").read_bytes())
    assert audit(package)["passes"] == [
        "pass_21.md: expected one pass_id matching the filename"
    ]
