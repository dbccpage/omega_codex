"""Operator binding and exact child-byte custody on the retained triangle host."""

from __future__ import annotations

import hashlib
import json
import sqlite3
import sys
from contextlib import closing

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance
from omega_engine_woland.tests.swarm.host_triangle_fixture import TriangleCase, cli


@pytest.mark.parametrize("removed", ["checker", "source", "policy"])
def test_triangle_requires_operator_to_pin_each_non_candidate_input(tmp_path, removed):
    paths = {key: tmp_path / key for key in ("checker", "candidate", "source", "policy")}
    for path in paths.values():
        path.write_bytes(b"{}")
    command = (sys.executable, "-B", *(str(paths[key]) for key in paths))
    sources = [paths[key] for key in ("checker", "source", "policy")]
    assert bind_acceptance("woland.swarm.triangle.v1", command, source_paths=sources)
    with pytest.raises(ValueError, match="TRIANGLE_OPERATOR_BINDING"):
        bind_acceptance("woland.swarm.triangle.v1", command,
                        source_paths=[path for path in sources if path != paths[removed]])


def test_triangle_child_output_commits_to_stderr_and_exit_type():
    from omega_engine_woland.infrastructure.swarm_triangle_host import captured_stdout

    command = ("python", "-B", "operator-checker")
    stdout, stderr = b"{}\n", b"diagnostic\r\n"
    output_sha256 = hashlib.sha256(stdout + b"\n--- stderr ---\n" + stderr).hexdigest()
    capture = {"schema_version": "woland.unsigned-checker-capture.v1",
               "command": list(command), "exit_code": 0, "stdout_hex": stdout.hex(),
               "stderr_hex": stderr.hex(), "authority_effect": "None", "authenticated": False}
    assert captured_stdout(capture, command, 0, output_sha256) == stdout
    for altered in ({"stderr_hex": ""}, {"exit_code": False}, {"command": ["from-candidate"]},
                    {"authenticated": True}, {"authority_effect": "grant"}, {"stdout_hex": "zz"}):
        with pytest.raises(ValueError, match="TRIANGLE_CAPTURE"):
            captured_stdout({**capture, **altered}, command, 0, output_sha256)


@pytest.mark.parametrize("corruption", ["missing", "boolean_exit", "duplicate_exit"])
def test_public_read_requires_the_result_in_this_episode_ledger(tmp_path, corruption):
    case = TriangleCase.create(tmp_path, family="equality", claim="exists", witness="000")
    state = case.pending()
    original = case.check(state)
    assert original["finding"] == "VERIFIED_ON_TERMS"
    state_bytes = state.read_bytes()
    with closing(sqlite3.connect(state.with_suffix(".episodes.sqlite3"))) as ledger, ledger:
        key = original["process"]["check_action_id"]
        raw = ledger.execute("SELECT result FROM episodes WHERE action_id = ?", (key,)).fetchone()[0]
        replacement = None
        if corruption == "boolean_exit":
            row = json.loads(raw)
            row["metadata"]["checker_capture"]["exit_code"] = False
            replacement = json.dumps(row)
        elif corruption == "duplicate_exit":
            assert raw.count('"exit_code":0') == 1
            replacement = raw.replace('"exit_code":0', '"exit_code":false,"exit_code":0')
        updated = ledger.execute("UPDATE episodes SET result = ? WHERE action_id = ?", (replacement, key))
        assert updated.rowcount == 1
    current = cli("next", "--state", state)["verdict_record"]["triangle_evaluation"]
    assert state.read_bytes() == state_bytes
    assert current["process"]["output_sha256"] == original["process"]["output_sha256"]
    assert current["finding"] == "OPEN_RESIDUAL"
    assert current["reason"] == "TRIANGLE_EPISODE_MISMATCH"
    assert current["certificate"] is None and current["check_identity_sha256"] is None
