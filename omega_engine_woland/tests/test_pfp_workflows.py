"""Woland drives every PFP workflow offline (WF1-WF49 and WF51; WF50 is PFP-only). AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import importlib
import json
from importlib.resources import files
from pathlib import Path

import pytest

from omega_engine_woland.entrypoints.pfp_workflows_cli import main
from omega_engine_woland.use_cases import pfp_workflows

ROOT = Path(__file__).resolve().parents[2]


def test_catalogue_is_wf1_to_wf49_and_wf51_to_wf57_exactly():
    ids = [row.wf_id for row in pfp_workflows.catalogue()]
    # WF50 maintains the PFP repository itself and is not ported.
    assert ids == [f"WF{n}" for n in (*range(1, 50), *range(51, 58))]


def test_every_family_has_a_positive_and_a_refused_fixture():
    base = pytest.importorskip("omega_engine_pfp.workflows.families.base")
    for wf_id, cls in pfp_workflows._families().items():
        expected = [e for _b, e in cls().fixtures().values()]
        assert any(e in base.POSITIVE for e in expected), wf_id
        assert base.REFUSED in expected, wf_id


def test_check_all_runs_every_workflow_without_spend(tmp_path):
    results = pfp_workflows.run_offline(workdir=tmp_path)
    report = pfp_workflows.summary(results)
    assert report["workflows"] == report["workflows_ok"] == 56
    assert report["mismatches"] == [] and report["spent_microusd"] == 0
    controls = {r.wf_id: r for r in results if r.case.endswith("_control")}
    assert set(controls) == {"WF1", "WF2", "WF3", "WF4", "WF5"}
    for wf_id, row in controls.items():
        declared = pfp_workflows.SEGREGATED_EXPECTATIONS[wf_id][row.case]
        assert row.verdict == row.expected == declared.label, row
    assert controls["WF1"].verdict == "status=PROVIDER_COMPLETED,failure_class=CERTIFICATE,calls=0"
    assert controls["WF3"].verdict.endswith(",calls=1")  # the miner ran; no solver was bought


def test_family_receipts_are_deterministic():
    first = pfp_workflows.run_offline(["WF7", "WF29"])
    again = pfp_workflows.run_offline(["WF7", "WF29"])
    assert first == again


def test_unknown_workflow_is_refused(capsys):
    assert main(["run", "WF99"]) == 2
    assert "UNKNOWN_WORKFLOW" in capsys.readouterr().out


def test_ported_files_match_their_recorded_hashes():
    manifest = json.loads(files("omega_engine_pfp.workflows").joinpath("SOURCE.json").read_text("utf-8"))
    rows = [row for group in manifest["files"].values() for row in group]
    assert len(rows) == 149
    for row in rows:
        data = (ROOT / row["target"]).read_bytes().replace(b"\r\n", b"\n")
        assert hashlib.sha256(data).hexdigest() == row["ported_sha256"], row["target"]


# --- Negative controls must show their declared rejection, not merely "not accepted" ---

def _inject_wf1(monkeypatch, *, control=None, replay=None):
    runtime = importlib.import_module("omega_engine_pfp.workflows.wf0001.runner").runtime
    check, replay_run = runtime.check_run, runtime.replay_run

    def check_run(root, path, **options):
        if control is not None and Path(root).name == "wrong_answer_control":
            return dict(control)
        return check(root, path, **options)

    def replay_fn(root):
        if replay is not None:
            return dict(replay)
        if control is not None and Path(root).name == "wrong_answer_control":
            # A verified replay of the injected outcome: only the outcome itself decides.
            return {"status": control.get("status"), "replay_verified": True}
        return replay_run(root)

    monkeypatch.setattr(runtime, "check_run", check_run)
    monkeypatch.setattr(runtime, "replay_run", replay_fn)


@pytest.mark.parametrize("control", [
    {"status": "INFRASTRUCTURE_ERROR"},
    {"status": "PROVIDER_COMPLETED", "failure_class": "NONE"},
    {"status": "UNKNOWN"},
    {},
    {"status": "TYPED_REFUSAL", "failure_class": "CERTIFICATE"},
])
def test_a_control_that_did_not_show_the_declared_rejection_is_a_mismatch(tmp_path, monkeypatch,
                                                                           control):
    # Regression: any status but HOST_ACCEPTED/REPLAY_FAILED used to pass the control.
    _inject_wf1(monkeypatch, control=control)
    report = pfp_workflows.summary(pfp_workflows.run_offline(["WF1"], tmp_path))
    assert report["workflows_ok"] == 0
    assert [m["case"] for m in report["mismatches"]] == ["wrong_answer_control"]


@pytest.mark.parametrize("replay", [
    {"status": "HOST_ACCEPTED"},
    {"status": "HOST_ACCEPTED", "replay_verified": "true"},
    {"status": "HOST_ACCEPTED", "replay_verified": 1},
    {"status": "PROVIDER_COMPLETED", "replay_verified": True},
])
def test_a_replay_without_replay_verified_true_and_the_same_status_is_a_mismatch(
        tmp_path, monkeypatch, replay):
    # Regression: replay.get("replay_verified", True) read a missing field as verified.
    _inject_wf1(monkeypatch, replay=replay)
    report = pfp_workflows.summary(pfp_workflows.run_offline(["WF1"], tmp_path))
    assert "accepted_path" in [m["case"] for m in report["mismatches"]]


def test_an_infrastructure_error_in_a_scripted_run_is_a_mismatch(tmp_path, monkeypatch):
    runner = importlib.import_module("omega_engine_pfp.workflows.wf0004.runner")
    run = runner.run

    def injected(spec, root, **options):
        if Path(root).name == "wrong_answer_control":
            return {"status": "INFRASTRUCTURE_ERROR"}
        return run(spec, root, **options)

    monkeypatch.setattr(runner, "run", injected)
    report = pfp_workflows.summary(pfp_workflows.run_offline(["WF4"], tmp_path))
    assert [m["case"] for m in report["mismatches"]] == ["wrong_answer_control"]
    assert report["mismatches"][0]["verdict"].startswith("status=INFRASTRUCTURE_ERROR")


def test_the_cli_exits_nonzero_on_a_control_mismatch(tmp_path, monkeypatch, capsys):
    _inject_wf1(monkeypatch, control={"status": "INFRASTRUCTURE_ERROR"})
    assert main(["run", "WF1", "--workdir", str(tmp_path)]) == 1
    capsys.readouterr()


def test_the_driver_imports_no_test_module():
    source = (ROOT / "omega_engine_woland" / "use_cases" / "pfp_workflows.py").read_text("utf-8")
    assert ".tests" not in source and "test_" not in source


def test_a_wf3_control_whose_miner_never_ran_is_a_mismatch(tmp_path, monkeypatch):
    # The declared refusal fields alone, without a miner invocation, are not the control.
    runner = importlib.import_module("omega_engine_pfp.workflows.wf0003.runner")
    run = runner.run

    def no_miner(spec, root, model, gateway_factory=None, **options):
        if Path(root).name == "bad_mining_control":
            return {"status": "TYPED_REFUSAL", "failure_class": "WF3_MINING_SCREEN_FAILED",
                    "solver_calls": 0}
        return run(spec, root, model, gateway_factory, **options)

    monkeypatch.setattr(runner, "run", no_miner)
    report = pfp_workflows.summary(pfp_workflows.run_offline(["WF3"], tmp_path))
    assert [m["case"] for m in report["mismatches"]] == ["bad_mining_control"]
    assert report["mismatches"][0]["verdict"].endswith(",calls=0")


def test_the_same_workdir_can_be_used_twice(tmp_path, capsys):
    assert main(["run", "WF1", "WF3", "WF7", "--workdir", str(tmp_path)]) == 0
    assert main(["run", "WF1", "WF3", "WF7", "--workdir", str(tmp_path)]) == 0
    capsys.readouterr()
    assert len([p for p in tmp_path.iterdir() if p.name.startswith("run-")]) == 2


def test_an_unusable_workdir_is_a_structured_refusal(tmp_path, capsys):
    blocker = tmp_path / "file"
    blocker.write_text("x", encoding="utf-8")
    assert main(["run", "WF1", "--workdir", str(blocker / "sub")]) == 2
    assert "WORKDIR_UNAVAILABLE" in capsys.readouterr().out


@pytest.mark.parametrize(("wf_id", "case", "path", "text"), [
    ("WF4", "wrong_answer_control", "task_correct", "False"),
    ("WF5", "wrong_answer_control", "task_correct", "False"),
    ("WF3", "bad_mining_control", "solver_calls", "0"),
])
def test_a_value_of_the_wrong_type_is_a_mismatch_even_if_it_prints_the_same(
        tmp_path, monkeypatch, wf_id, case, path, text):
    # Regression: comparing rendered strings let "False" stand for False and "0" for 0.
    folder = pfp_workflows.SEGREGATED[wf_id][0]
    runner = importlib.import_module(f"omega_engine_pfp.workflows.{folder}.runner")
    run = runner.run

    def retyped(*args, **options):
        result = run(*args, **options)
        root = args[1] if len(args) > 1 else options["root"]
        if Path(root).name == case:
            result = dict(result, **{path: text})
        return result

    monkeypatch.setattr(runner, "run", retyped)
    rows = pfp_workflows.run_offline([wf_id], tmp_path)
    bad = [r for r in rows if not r.ok]
    assert [r.case for r in bad] == [case]
    assert bad[0].verdict == bad[0].expected  # it renders identically and is still refused
