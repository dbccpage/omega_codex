"""Selected sync uses actual file copying; read-only Git census ports are isolated."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_operations.infrastructure.packaging import MirrorRecoveryFactory
from omega_engine_operations.use_cases.packaging import sync_cross_host_skills as sync

PACKAGE = {
    "SKILL.md": b"# Demo\n\n[Guide](references/guide.md)\n",
    "references/guide.md": b"Guide.\n",
}


@pytest.fixture
def estate(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    assert sync.CANONICAL_SKILL_ROOT == "omega_engine/moscow/operads/skills"
    assert sync.CANONICAL_SKILL_ROOT not in sync.HOST_SKILL_ROOTS
    for host in (sync.CANONICAL_SKILL_ROOT, *sync.HOST_SKILL_ROOTS):
        for name, raw in PACKAGE.items():
            path = tmp_path / host / "demo" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    monkeypatch.setattr(sync, "host_root_is_tracked", lambda root, host: (root / host).is_dir())
    monkeypatch.setattr(
        sync, "git_tracked_relpaths", lambda root, host: [f"demo/{name}" for name in PACKAGE]
    )
    return tmp_path


def _snapshot(root: Path) -> dict[str, bytes]:
    return {
        path.relative_to(root).as_posix(): path.read_bytes()
        for path in root.rglob("*")
        if path.is_file()
    }


def _main(root: Path, *argv: str) -> int:
    return sync.main(
        ["--root", str(root), *argv],
        recovery_factory=MirrorRecoveryFactory(),
    )


def test_selected_check_ignores_unrelated_index_case_split_but_not_selected_split(
    estate, monkeypatch, capsys
):
    def unrelated_index(root, host):
        other = "OTHER/guide.md" if host == sync.HOST_SKILL_ROOTS[0] else "other/guide.md"
        return [*[f"demo/{name}" for name in PACKAGE], other]

    monkeypatch.setattr(sync, "git_tracked_relpaths", unrelated_index)
    assert _main(estate, "--check", "--skills", "demo") == 0
    capsys.readouterr()

    def selected_index(root, host):
        guide = (
            "demo/references/GUIDE.md"
            if host == sync.HOST_SKILL_ROOTS[0]
            else "demo/references/guide.md"
        )
        return ["demo/SKILL.md", guide]

    monkeypatch.setattr(sync, "git_tracked_relpaths", selected_index)
    assert _main(estate, "--check", "--skills", "demo") == 1
    assert "tracked-path case/name split" in capsys.readouterr().out


