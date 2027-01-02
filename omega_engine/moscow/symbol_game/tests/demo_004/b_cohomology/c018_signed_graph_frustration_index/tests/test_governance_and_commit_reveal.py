"""Test budget gate, provisional evaluation, and Woland gate."""

from __future__ import annotations

import json
import pathlib
import pytest

from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance import (
    commit_reveal_runner,
)
from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance.budget_gate import (
    verify_budget,
)
from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance.commit_reveal_runner import (
    run_provisional_evaluation,
)
from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance.woland_gate import (
    evaluate_woland_gate,
)

C018_DIR = pathlib.Path(__file__).parent.parent


@pytest.fixture(autouse=True)
def _isolated_manifest(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch) -> None:
    data = json.loads(commit_reveal_runner.MANIFEST_FILE.read_text(encoding="utf-8"))
    data["files"] = {
        rel: commit_reveal_runner.sha256_of_file(C018_DIR / rel) for rel in data["files"]
    }
    tmp_manifest = tmp_path / "manifest.json"
    tmp_manifest.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    monkeypatch.setattr(commit_reveal_runner, "MANIFEST_FILE", tmp_manifest)


def test_budget_gate_enforcement():
    ok, _ = verify_budget({"tier": "T3", "billed_cost_usd": 0.50, "allow_fallbacks": False})
    assert ok is True
    fail, _ = verify_budget({"tier": "T3", "billed_cost_usd": 1.50, "allow_fallbacks": False})
    assert fail is False
    missing, msg = verify_budget({"tier": "T3", "allow_fallbacks": False})
    assert missing is False
    assert "billed_cost_usd" in msg


def test_provisional_evaluation_refuses_unreceipted_cost():
    receipt = run_provisional_evaluation()
    verdict = receipt["provisional_verdict"]
    assert verdict["verdict"] == "REFERENCE_SELF_INCONSISTENT"
    assert verdict["details"]["commit_reveal_enforced"] is False
    assert receipt["evaluation"]["budget_passed"] is False


def test_gate_refuses_zero_of_zero_mutations():
    """Counterexample (C054): an empty mutation suite must never be consistent."""
    base = {
        "passed_cases": 5,
        "total_cases": 5,
        "mutations_total": 4,
        "mutations_killed": 4,
        "budget_passed": True,
    }
    assert evaluate_woland_gate(base)["verdict"] == "REFERENCE_SELF_CONSISTENT"
    assert evaluate_woland_gate({**base, "mutations_total": 0, "mutations_killed": 0})[
        "verdict"
    ] == ("REFERENCE_SELF_INCONSISTENT")
