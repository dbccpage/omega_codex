"""Real native composition, patch application, fixed checks and file-backed lineage."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine.moscow.operads.contracts.ddc_code_repair_v1 import (
    CodeRepairRequestV1,
    LocalCheckV1,
    canonical,
)
from omega_engine.moscow.operads.domain.value_objects.content_digest import ContentDigest
from omega_engine.moscow.operads.infrastructure.ddc_code_repair import load_code_repair_family
from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import check_inventory
from omega_engine_prompt_civilization.infrastructure.genealogy_adapter import FileGenealogyAdapter
from omega_engine_woland.entrypoints.code_repair_cli import main
from omega_engine_woland.infrastructure.ddc_code_repair import CodeRepairRuntime
from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter
from omega_engine_woland.infrastructure.estates.prompt_civ_genealogy import (
    PromptCivGenealogyAdapter,
)

# Test-owned toy inputs. Runtime coverage does not import the archived example CLI.
SOURCE = b"def adjust(n):\n    return n if n < 0 else n - 1\n"
CHECK = b"import app, sys\nassert app.adjust(int(sys.argv[1])) == int(sys.argv[2])\n"
PATCH = """diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def adjust(n):
-    return n if n < 0 else n - 1
+    return n if n < 0 else n + 1
"""

ROOT = Path(__file__).resolve().parents[2]


def test_family_reuses_the_existing_inventory_and_keeps_admission_separate():
    family = load_code_repair_family(ROOT, executor_digest=ContentDigest.sha256("1" * 64))
    assert check_inventory(ROOT, family.inventory) == []
    assert len(family.documents) == 6
    assert all(not document.operations[0].lifecycle.is_executable for document in family.documents)
    assert all(document.operations[0].residual_status == "unknown" for document in family.documents)


class ObservedImmune:
    """Record actual port inputs and delegate to the real OEEIS diagnostic adapter."""
    def __init__(self):
        self.actual = OeeisImmuneAdapter(ROOT).as_candidate_checker()
        self.calls = []

    def check_candidate(self, **kwargs):
        self.calls.append(kwargs)
        return self.actual.check_candidate(**kwargs)


class ObservedLearning:
    def __init__(self):
        self.calls = []

    def completed(self, run_directory, *, outcome, origin="session"):
        raw = (Path(run_directory) / "receipt.json").read_bytes()
        self.calls.append((json.loads(raw), outcome, origin))


def setup(tmp_path, patch=PATCH, checks=None):
    source = tmp_path / "source"
    source.mkdir()
    for name, raw in (("app.py", SOURCE), ("check.py", CHECK)):
        (source / name).write_bytes(raw)
    request = CodeRepairRequestV1(
        run_key="repair-1", objective="Fix the positive branch, preserve the negative branch",
        sources={"app.py": hashlib.sha256(SOURCE).hexdigest(), "check.py": hashlib.sha256(CHECK).hexdigest()},
        write_paths=("app.py",), candidate_patch=patch,
        checks=checks or (
            LocalCheckV1(check_id="positive", argv=(sys.executable, "check.py", "2", "3")),
            LocalCheckV1(check_id="negative", argv=(sys.executable, "check.py", "-2", "-2")),
        ),
    )
    immune, learning = ObservedImmune(), ObservedLearning()
    run = tmp_path / "run"
    runtime = CodeRepairRuntime(
        request, source, run, repo_root=ROOT, immune_checker=immune,
        genealogy=PromptCivGenealogyAdapter(run / "lineage.jsonl"), learning=learning,
    )
    return runtime, request, immune, learning


def test_effective_patch_has_actual_checks_and_one_identity_across_ports(tmp_path):
    runtime, request, immune, learning = setup(tmp_path)
    result = runtime.run()
    record = result["execution"]
    state = record["terminal"]["state"]
    assert record["outcome"] == "REPAIRED"
    assert [row["returncode"] for row in state["baseline"]] == [1, 0]
    assert [row["returncode"] for row in state["after"]] == [0, 0]
    assert [row["op"] for row in record["native_run"]["steps"]] == [
        "ddc-code-repair-" + stage for stage in "creimt"
    ]
    assert record["native_run"]["native_plan_digest"]
    assert record["mathematical_measurement"] == "NOT_MEASURED"
    assert record["source_application"] == "NOT_PERFORMED"
    assert record["terminal"]["admission"] == "Unadmitted"
    assert record["terminal"]["production_activation"] == "HOLD"
    assert (runtime.source_root / "app.py").read_bytes() == SOURCE
    assert b"else n + 1" in (runtime.workspace / "app.py").read_bytes()
    assert not list(runtime.workspace.rglob("*.pyc"))
    assert all(row["environment_profile"] == "woland.ddc-local-checks.v1"
               for row in state["baseline"] + state["after"])
    assert not state["integration_residuals"]
    assert len(immune.calls) == 1
    assert immune.calls[0]["run_key"] == request.run_key
    assert immune.calls[0]["candidate_id"] == request.candidate_id
    assert immune.calls[0]["candidate_bytes"] == request.candidate_patch.encode()
    assert state["immune_observation"]["observation"]["verdict"] == "NOT_MEASURED"
    child = "candidate:" + request.run_key + ":" + request.candidate_id
    entry = FileGenealogyAdapter(runtime.run_directory / "lineage.jsonl").get_lineage(child).value
    guidance = json.loads(entry.next_run_guidance)
    assert guidance["run_key"] == request.run_key
    assert guidance["candidate_id"] == request.candidate_id
    assert guidance["request_digest"] == state["request_digest"]
    assert len(learning.calls) == 1
    assert learning.calls[0][1:] == ("REPAIRED", "ddc-code-repair")
    assert canonical(learning.calls[0][0]) == canonical(record)
    assert result["learning_notification"]["status"] == "OBSERVED"


@pytest.mark.parametrize(("replacement", "outcome", "after"), [
    ("n if n < 0 else n - 2", "INEFFECTIVE", [1, 0]),
    ("n + 1", "REGRESSION", [0, 1]),
])
def test_ineffective_and_regressive_patches_are_real_observations(tmp_path, replacement, outcome, after):
    runtime, _, _, _ = setup(tmp_path, PATCH.replace("+    return n if n < 0 else n + 1", "+    return " + replacement))
    record = runtime.run()["execution"]
    assert record["outcome"] == outcome
    assert [row["returncode"] for row in record["terminal"]["state"]["after"]] == after
    assert (runtime.source_root / "app.py").read_bytes() == SOURCE


def test_changed_source_refuses_without_rewriting_the_authored_edit(tmp_path):
    runtime, _, _, _ = setup(tmp_path)
    changed = b"# concurrent authored change\n" + SOURCE
    (runtime.source_root / "app.py").write_bytes(changed)
    record = runtime.run()["execution"]
    assert record["outcome"] == "REFUSED"
    assert record["terminal"]["state"]["refusal"]["code"] == "SOURCE_CHANGED"
    assert not record["terminal"]["state"]["baseline"]
    assert (runtime.source_root / "app.py").read_bytes() == changed


def test_source_changed_after_capture_is_refused_before_checks(tmp_path):
    runtime, _, _, _ = setup(tmp_path)
    bindings = runtime.bindings()
    capture = bindings["ddc-code-repair-c"]

    def concurrent_edit(value):
        captured = capture(value)
        (runtime.source_root / "app.py").write_bytes(b"# edited\n" + SOURCE)
        return captured

    bindings["ddc-code-repair-c"] = concurrent_edit
    record = runtime.run(executor_bindings=bindings)["execution"]
    assert record["terminal"]["state"]["refusal"]["code"] == "SOURCE_CHANGED"
    assert not record["terminal"]["state"]["baseline"]


@pytest.mark.parametrize("target", ["check.py", "../outside.py"])
def test_patch_cannot_edit_read_only_or_outside_paths(tmp_path, target):
    patch = PATCH.replace("a/app.py", "a/" + target).replace("b/app.py", "b/" + target)
    runtime, _, _, _ = setup(tmp_path, patch)
    outside = tmp_path / "outside.py"
    outside.write_bytes(b"preserve")
    record = runtime.run()["execution"]
    assert record["outcome"] == "REFUSED"
    assert record["terminal"]["state"]["refusal"]["code"] in {"PATCH_SCOPE_REFUSED", "PATCH_REFUSED"}
    assert outside.read_bytes() == b"preserve"
    assert (runtime.workspace / "check.py").read_bytes() == CHECK


def test_unavailable_executor_refuses_before_any_effect(tmp_path):
    runtime, _, immune, learning = setup(tmp_path)
    bindings = runtime.bindings()
    del bindings["ddc-code-repair-e"]
    record = runtime.run(executor_bindings=bindings)["execution"]
    assert record["native_run"]["refusal"]["code"] == "NOT_EXECUTABLE"
    assert record["native_run"]["steps"] == []
    assert record["terminal"] is None
    assert not runtime.run_directory.exists()
    assert not immune.calls and not learning.calls


def test_unavailable_check_is_not_a_motivating_failure(tmp_path):
    runtime, _, _, _ = setup(tmp_path, checks=(
        LocalCheckV1(check_id="missing", argv=(str(tmp_path / "absent-executable"),)),
    ))
    record = runtime.run()["execution"]
    state = record["terminal"]["state"]
    assert state["refusal"]["code"] == "CHECK_UNAVAILABLE"
    assert record["outcome"] == "REFUSED"
    assert not state["after"]
    assert (runtime.workspace / "app.py").read_bytes() == SOURCE


def test_existing_output_is_not_overwritten(tmp_path):
    runtime, _, _, _ = setup(tmp_path)
    runtime.run_directory.mkdir()
    existing = runtime.run_directory / "receipt.json"
    existing.write_bytes(b"preserve existing run")
    record = runtime.run()["execution"]
    assert record["outcome"] == "REFUSED"
    assert record["terminal"]["state"]["refusal"]["code"] == "OUTPUT_CONFLICT"
    assert existing.read_bytes() == b"preserve existing run"


@pytest.mark.parametrize("path", ["../app.py", "/app.py", "a/../app.py", ".GIT/config", "a\\b.py", "NUL", "app.py:stream"])
def test_scope_wire_rejects_path_aliases(path):
    with pytest.raises(ValidationError):
        CodeRepairRequestV1(
            run_key="scope", objective="Bounded repair", sources={path: "0" * 64}, write_paths=(path,),
            candidate_patch=PATCH, checks=(LocalCheckV1(check_id="one", argv=(sys.executable,)),),
        )


def test_timeout_boolean_is_not_an_integer_budget():
    with pytest.raises(ValidationError):
        LocalCheckV1.model_validate_json('{"check_id":"one","argv":["python"],"timeout_seconds":true}')


def test_cli_runs_the_same_bound_pipeline(tmp_path, capsys):
    runtime, request, _, _ = setup(tmp_path)
    request_file = tmp_path / "input.json"
    request_file.write_text(request.model_dump_json(), encoding="utf-8")
    assert main(["--request", str(request_file), "--source-root", str(runtime.source_root),
                 "--run-directory", str(runtime.run_directory), "--repo-root", str(ROOT)]) == 0
    summary = json.loads(capsys.readouterr().out)
    assert summary["outcome"] == "REPAIRED"
    assert summary["native_steps"] == 6
    assert summary["candidate_id"] == request.candidate_id


def test_missing_selected_native_host_refuses_without_effects(tmp_path, capsys, monkeypatch):
    runtime, request, _, _ = setup(tmp_path)
    request_file = tmp_path / "input.json"
    request_file.write_text(request.model_dump_json(), encoding="utf-8")
    monkeypatch.setenv("OMEGA_SYMBOL_GAME_HOST", str(tmp_path / "missing-native-host.exe"))
    assert main(["--request", str(request_file), "--source-root", str(runtime.source_root),
                 "--run-directory", str(runtime.run_directory), "--repo-root", str(ROOT)]) == 2
    assert json.loads(capsys.readouterr().out)["outcome"] == "REFUSED"
    assert not runtime.run_directory.exists()


def test_inherited_git_addresses_cannot_redirect_the_working_copy(tmp_path, monkeypatch):
    runtime, _, _, _ = setup(tmp_path)
    external = tmp_path / "external-git"
    external.mkdir()
    marker = external / "preserve.txt"
    marker.write_bytes(b"not the working copy")
    monkeypatch.setenv("GIT_DIR", str(external))
    monkeypatch.setenv("GIT_WORK_TREE", str(tmp_path / "external-worktree"))
    monkeypatch.setenv("GIT_OBJECT_DIRECTORY", str(external / "objects"))
    monkeypatch.setenv("PYTHONPYCACHEPREFIX", str(external / "bytecode"))
    monkeypatch.setenv("PYTHONOPTIMIZE", "2")
    record = runtime.run()["execution"]
    assert record["outcome"] == "REPAIRED"
    assert [row["returncode"] for row in record["terminal"]["state"]["baseline"]] == [1, 0]
    assert marker.read_bytes() == b"not the working copy"
    assert sorted(path.name for path in external.iterdir()) == ["preserve.txt"]
