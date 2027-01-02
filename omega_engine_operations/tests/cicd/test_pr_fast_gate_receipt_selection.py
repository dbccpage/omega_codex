"""Receipt snapshots retain code bytes without becoming executable PR tests."""

from pathlib import Path

import pytest

from omega_engine_operations.use_cases.cicd import pr_fast_gate


def test_selection_excludes_receipt_snapshots_but_keeps_live_receipt_tests(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    live = "omega_engine/moscow/woland/tests/spine/test_connection_matrix.py"
    live_receipt = "omega_engine/moscow/woland/tests/receipts/test_reader.py"
    live_module_test = "omega_engine/moscow/woland/tests/test_runtime.py"
    snapshots = [
        "receipts/review/test_snapshot.py",
        "omega_engine/moscow/operads/receipts/review/baseline_bytes/"
        "omega_engine/moscow/woland/tests/spine/test_connection_matrix.py",
        "omega_engine/moscow/woland/receipts/review/test_runtime.py",
    ]
    inventory = [live, live_receipt, live_module_test, *snapshots]
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *_args: "\n".join(inventory))
    selected, changed = pr_fast_gate.select_tests(
        tmp_path, [live, live_receipt, *snapshots, "omega_engine/moscow/woland/runtime.py"]
    )
    assert selected == sorted([live, live_receipt]) + [live_module_test]
    assert changed == {live, live_receipt}
