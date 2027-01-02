"""sprint-oe-paper-009: skill map + estate path gate + cull readiness."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.domain.research.paper_run_graph import PaperRunGraphError
from omega_engine_woland.entrypoints.research.plan_cli import main as plan_main
from omega_engine_woland.infrastructure.research.carrier_adapter import (
    DefaultPaperCarrierAdapter,
    archive_readiness_report,
    cull_readiness_report,
    enforce_estate_path_gate,
    list_program_ids,
    load_program_profile,
    resolve_program_id,
)
from omega_engine_woland.use_cases.research.paper_plan import plan_with_program


def test_all_mapped_skills_have_profiles():
    ids = set(list_program_ids())
    # every skill in map should resolve
    for skill in (
        "rip-program-foc-po",
        "rip-program-qm",
        "rip-program-gtla",
        "rip-program-mub",
        "rip-program-gr",
        "rip-program-engine",
        "rip-program-q",
        "rip-program-lean4",
        "rip-program-atlas",
        "rip-program-fermion-sign",
        "rip-program-mind-auth",
        "rip-program-hcd",
    ):
        pid = resolve_program_id(skill)
        assert pid in ids
        p = load_program_profile(pid)
        assert p.authority_effect == "None"


def test_resolve_aliases():
    assert resolve_program_id("quantum") == "qm"
    assert resolve_program_id("foc_po") == "foc-po"


def test_estate_gate_refuses_outside(tmp_path: Path):
    # paper outside foc-po estate
    paper = tmp_path / "elsewhere" / "pkg"
    paper.mkdir(parents=True)
    (paper / "docs").mkdir()
    (paper / "paper.md").write_text("# x\n", encoding="utf-8")
    (paper / "docs" / "claim_ir.yaml").write_text(
        "schema_version: v1\nclaims: []\n", encoding="utf-8"
    )
    profile = load_program_profile("foc-po")
    with pytest.raises(PaperRunGraphError, match="estate path gate"):
        enforce_estate_path_gate(paper, profile, repo_root=tmp_path)


def test_estate_gate_allows_under_path(tmp_path: Path):
    base = (
        tmp_path
        / "omega_engine"
        / "research"
        / "published"
        / "004_projection_obstruction"
        / "000_x"
    )
    base.mkdir(parents=True)
    (base / "docs").mkdir()
    (base / "paper.md").write_text("# p\n", encoding="utf-8")
    (base / "docs" / "claim_ir.yaml").write_text(
        "schema_version: v1\nclaims:\n  - claim_id: A1\n    mechanization_class: SCOPE_FENCE\n",
        encoding="utf-8",
    )
    profile = load_program_profile("foc-po")
    enforce_estate_path_gate(base, profile, repo_root=tmp_path)
    payload = plan_with_program(
        base, "foc-po", enforce_estate=True, repo_root=tmp_path,
        carrier_port=DefaultPaperCarrierAdapter(),
    )
    assert payload["program"]["id"] == "foc-po"


def test_archive_readiness_never_deletes_and_reports_cull():
    report = archive_readiness_report()
    assert "rows" in report
    assert report["delete_skills_now"] is False
    assert report["authority_effect"] == "None"
    # CLI report does not delete; after operator cull, skills_on_disk may be empty
    assert isinstance(report["skills_on_disk"], list)
    if report.get("skills_culled"):
        assert report["skills_on_disk"] == []
        assert report["all_archive_ready"] is True
        assert report["delete_forbidden"] is False
        assert report["archive_only"] is False
    else:
        assert report["delete_forbidden"] is True
        assert report["archive_only"] is True
    # alias still works
    assert "delete_skills_now" in cull_readiness_report()


def test_cli_skill_map_and_archive():
    assert plan_main(["skill-map"]) == 0
    assert plan_main(["archive-readiness"]) == 0
    assert plan_main(["cull-readiness"]) == 0
