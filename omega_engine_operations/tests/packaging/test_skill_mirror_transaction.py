"""Real filesystem and two-process recovery at the production packaging seam."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from omega_engine_operations.controllers import skill_mirror_cli
from omega_engine_operations.infrastructure.concurrency import AdvisoryFileLockFactory
from omega_engine_operations.infrastructure.packaging import IcMirrorRecoveryEnvironment
from omega_engine_operations.use_cases.packaging import sync_cross_host_skills as sync
from omega_engine_operations.use_cases.packaging.skill_mirror_recovery import (
    CONTROL,
    MirrorRecovery,
)

OLD = {"SKILL.md": b"# Demo\r\n", "references/guide.md": b"Old guide\r\n"}
NEW = {"SKILL.md": b"# Changed\n", "references/guide.md": b"Changed guide\n", "new.txt": b"new\n"}


@pytest.fixture
def estate(tmp_path, monkeypatch):
    for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS):
        for name, raw in OLD.items():
            path = tmp_path / host / "demo" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    monkeypatch.setattr(sync, "host_root_is_tracked", lambda *args: True)
    monkeypatch.setattr(sync, "git_tracked_relpaths", lambda *args: None)
    return tmp_path


def snapshot(root):
    return {
        host: {
            p.relative_to(root / host / "demo").as_posix(): p.read_bytes()
            for p in (root / host / "demo").rglob("*")
            if p.is_file()
        }
        for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS)
    }


def update(root):
    for name, raw in NEW.items():
        (root / sync.DEFAULT_SOURCE_HOST / "demo" / name).write_bytes(raw)


def run(root):
    return skill_mirror_cli.main(["--root", str(root), "--skills", "demo"])


def recovery(root):
    return MirrorRecovery(
        sync.FourHostSkillMirror(root),
        ["demo"],
        environment=IcMirrorRecoveryEnvironment(),
        lock_factory=AdvisoryFileLockFactory(),
    )


def test_rollback_refuses_unrelated_new_destination_files(estate):
    state = recovery(estate)
    with state.lock:
        state.begin()
    foreign = estate / sync.HOST_SKILL_ROOTS[2] / "demo" / "host-authored.md"
    foreign.write_bytes(b"preserve")
    before = snapshot(estate)
    assert run(estate) == 1
    assert snapshot(estate) == before
    assert state.pending.exists()


CHILD = """
import sys
from pathlib import Path
from omega_engine_operations.use_cases.packaging.sync_cross_host_skills import FourHostSkillMirror
from omega_engine_operations.use_cases.packaging.skill_mirror_recovery import MirrorRecovery
from omega_engine_operations.infrastructure.concurrency import AdvisoryFileLockFactory
from omega_engine_operations.infrastructure.packaging import IcMirrorRecoveryEnvironment
r = MirrorRecovery(
    FourHostSkillMirror(Path(sys.argv[1])),
    ['demo'],
    environment=IcMirrorRecoveryEnvironment(),
    lock_factory=AdvisoryFileLockFactory(),
)
with r.lock:
    r.begin()
    for host in r.mirror.hosts[1:2]:
        r.mirror.copy_package('demo', host)
    print('READY', flush=True)
    sys.stdin.read()
"""


