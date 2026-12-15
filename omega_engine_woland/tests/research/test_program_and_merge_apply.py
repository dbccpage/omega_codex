"""sprint-oe-paper-008: program profiles + merge-apply."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.domain.research.paper_run_graph import (
    PaperRunGraphError,
)
from omega_engine_woland.infrastructure.research.carrier_adapter import (
    list_program_ids,
    load_program_profile,
)
from omega_engine_woland.use_cases.research.paper_plan import (
    plan_with_program,
)
from omega_engine_woland.entrypoints.research.plan_cli import (
    main as plan_main,
)
from omega_engine_woland.infrastructure.research.increment_pad import (
    open_increment_pad,
    run_py_adversary,
)
from omega_engine_woland.use_cases.research.merge_apply import (
    merge_apply,
)
from omega_engine_woland.runtime import wire_research_protocols


@pytest.fixture(autouse=True)
def setup_ports():
    wire_research_protocols()


@pytest.fixture()
def mini_paper(tmp_path: Path) -> Path:
    (tmp_path / "omega_engine_py").mkdir(exist_ok=True)
    root = (
        tmp_path
        / "omega_engine"
        / "research"
        / "published"
        / "003_quantum_foundations"
        / "pkg"
    )
    root.mkdir(parents=True, exist_ok=True)
    (root / "docs").mkdir(exist_ok=True)
    (root / "paper.md").write_text("# P\n", encoding="utf-8")
    (root / "docs" / "claim_ir.yaml").write_text(
        "schema_version: claim_ir/v1\nclaims:\n  - claim_id: C1\n"
        "    mechanization_class: PYTHON_INSTANCE\n",
        encoding="utf-8",
    )
    return root


@pytest.fixture()
def mini_foc_paper(tmp_path: Path) -> Path:
    (tmp_path / "omega_engine_py").mkdir(exist_ok=True)
    root = (
        tmp_path
        / "omega_engine"
        / "research"
        / "published"
        / "004_projection_obstruction"
        / "pkg"
    )
    root.mkdir(parents=True, exist_ok=True)
    (root / "docs").mkdir(exist_ok=True)
    (root / "paper.md").write_text("# P\n", encoding="utf-8")
    (root / "docs" / "claim_ir.yaml").write_text(
        "schema_version: claim_ir/v1\nclaims:\n  - claim_id: C1\n"
        "    mechanization_class: PYTHON_INSTANCE\n",
        encoding="utf-8",
    )
    return root


def test_list_and_load_profiles():
    ids = list_program_ids()
    assert "engine" in ids
    assert "foc-po" in ids
    assert "gtla" in ids
    assert "qm" in ids
    p = load_program_profile("engine")
    assert p.authority_effect == "None"
    assert "package_build" in p.extra_obligation_kinds


def test_unknown_program():
    with pytest.raises(PaperRunGraphError, match="unknown program"):
        load_program_profile("nope-not-real")


def test_plan_with_program(mini_paper: Path):
    payload = plan_with_program(mini_paper, "qm")
    assert payload["program"]["id"] == "qm"
    obs = payload["graph"]["obligations"]
    assert any(o["claim_id"] == "PROGRAM-QM" for o in obs)
    assert any("program=qm" in n for n in payload["uncovered_notes"])


def test_cli_programs():
    assert plan_main(["programs"]) == 0


def test_cli_plan_program(mini_foc_paper: Path, capsys):
    rc = plan_main(["plan", str(mini_foc_paper), "--program", "foc-po"])
    assert rc == 0
    out = capsys.readouterr().out
    assert "program: foc-po" in out
    assert "PLAN_OK" in out


def test_merge_apply_requires_accept(mini_paper: Path):
    pad = open_increment_pad(mini_paper, "R-M", lanes="prose,py")
    # fix py to pass
    (Path(pad.pad_root) / "py" / "candidate.py").write_text(
        f"RESIDUAL_ID = {pad.residual_id!r}\n\ndef extend_marker() -> str:\n    return RESIDUAL_ID\n",
        encoding="utf-8",
    )
    pad = run_py_adversary(pad)
    assert pad.adversary_status == "pass"
    with pytest.raises(PaperRunGraphError, match="P3-07D/P3-07A"):
        merge_apply(pad.pad_root, authorizer_accept=False)


def test_merge_apply_true_boolean_still_refuses(mini_paper: Path):
    pad = open_increment_pad(mini_paper, "R-M2", lanes="prose,py")
    (Path(pad.pad_root) / "py" / "candidate.py").write_text(
        f"RESIDUAL_ID = {pad.residual_id!r}\n\ndef extend_marker() -> str:\n    return RESIDUAL_ID\n",
        encoding="utf-8",
    )
    pad = run_py_adversary(pad)
    with pytest.raises(PaperRunGraphError, match="P3-07D/P3-07A"):
        merge_apply(pad.pad_root, authorizer_accept=True, operator_id="tester")
    assert not (mini_paper / "docs" / "scratchpad" / "_merged").exists()
