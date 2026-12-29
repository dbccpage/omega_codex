"""Exercise the residual-honesty entry point and validator wiring."""

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]


def test_module_accepts_the_resolved_live_residual_labels() -> None:
    result = subprocess.run(
        [sys.executable, "-m", "omega_engine.moscow.operads.skill_operad.residual_honesty", "--json"],
        cwd=ROOT, capture_output=True, text=True, check=False, timeout=60,
    )
    assert "Traceback" not in result.stderr, result.stderr
    receipt = json.loads(result.stdout)
    assert result.returncode == 0
    assert receipt["error_count"] == 0
    assert receipt["errors"] == []
    assert receipt["legacy_residual_observations"] == 7
    assert receipt["authority_effect"] == "None"


def test_validator_wires_the_honesty_check() -> None:
    from omega_engine.moscow.operads.skill_operad import validate_operad
    from omega_engine.moscow.operads.skill_operad.residual_honesty import run_checks

    assert validate_operad.residual_honesty_checks is run_checks
