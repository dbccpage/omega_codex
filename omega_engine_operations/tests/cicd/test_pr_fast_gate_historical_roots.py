"""Restored historical packages keep their bytes without entering active Python checks."""

from pathlib import Path

import pytest

from omega_engine_operations.use_cases.cicd import pr_fast_gate

HISTORICAL = [
    "omega_engine_research_papers/controllers/cli.py",
    "omega_engine_research_papers/tests/test_cli.py",
    "_kits/paper_template/tools/rebuild_release.py",
    "_kits/paper_template/tests/test_rebuild_release.py",
]
LIVE = "omega_engine_applications/omega_codex_apps/codex_papers/controllers/cli.py"
LIVE_TEST = "omega_engine_applications/omega_codex_apps/codex_papers/tests/test_cli.py"


def test_lint_reads_live_python_and_leaves_historical_python_out() -> None:
    assert pr_fast_gate.lintable_python([*HISTORICAL, LIVE, "README.md"]) == [LIVE]


def test_a_path_that_only_resembles_a_historical_root_is_still_linted() -> None:
    near = ["omega_engine_research_papers_v2/a.py", "atlas/_kits/b.py"]
    assert pr_fast_gate.lintable_python(near) == near


def test_historical_tests_are_not_selected(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    for name in [*HISTORICAL, LIVE, LIVE_TEST]:
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / name).write_text("", encoding="utf-8")
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *_args: "\n".join([*HISTORICAL, LIVE, LIVE_TEST]))
    assert pr_fast_gate.select_tests(tmp_path, HISTORICAL) == ([], set())
    assert pr_fast_gate.select_tests(tmp_path, [*HISTORICAL, LIVE]) == ([LIVE_TEST], set())
