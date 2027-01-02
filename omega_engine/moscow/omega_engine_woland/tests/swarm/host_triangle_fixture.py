"""Drive the retained public host with local role replies and a real checker subprocess."""

from __future__ import annotations

import hashlib
import io
import json
import sqlite3
import sys
from contextlib import closing, redirect_stdout
from dataclasses import dataclass
from itertools import product
from pathlib import Path

from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.teamwork_state import save_teamwork_state
from omega_engine_woland.tests.teamwork_support import advance_until
from omega_engine_woland.use_cases.teamwork import TeamworkObservation, TeamworkRun

CHECKER_ID = "woland.swarm.triangle.v1"
CHECKER_PATH = Path(__file__).resolve().parents[2] / "domain" / "swarm_triangle.py"
W01_CASES = (Path(__file__).resolve().parents[3] / "omega_engine_ppo/plans/sprints/w01"
             / "evidence/inventory_receipt.json")
ALL_CLAIMS = {"version": "2026-11-20", "permitted_claims": ["exists", "empty"]}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def cli(*arguments):
    stdout = io.StringIO()
    with redirect_stdout(stdout):
        status = main(["teamwork", *map(str, arguments)])
    text = stdout.getvalue()
    try:
        report = json.loads(text)
    except ValueError as exc:
        raise AssertionError(f"CLI returned {status} without a JSON report: {text[-800:]}") from exc
    assert "error" not in report, (status, report)
    return report


def expected_rows(family):
    return [{"assignment": f"{a}{b}{c}", "AB": a == b, "BC": b == c,
             "AC": a == c if family == "equality" else a != c}
            for a, b, c in product((0, 1), repeat=3)]


def episode_rows(state):
    path = state.with_suffix(".episodes.sqlite3")
    assert path.is_file()
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as ledger:
        return [(key, json.loads(result) if result is not None else None)
                for key, result in ledger.execute("SELECT action_id, result FROM episodes ORDER BY ordinal")]


@dataclass
class TriangleCase:
    directory: Path

    @classmethod
    def create(cls, directory, *, family, claim, witness=None, success=None, policy=None, checker=None):
        directory.mkdir(parents=True, exist_ok=True)
        case = cls(directory)
        candidate = {"claim": claim}
        if witness is not None:
            candidate["witness"] = witness
        if success is not None:
            candidate["success"] = success
        write_json(case.path("candidate"), candidate)
        write_json(case.path("source"), {"family": family})
        write_json(case.path("policy"), ALL_CLAIMS if policy is None else policy)
        case.path("checker").write_bytes(CHECKER_PATH.read_bytes() if checker is None else checker)
        return case

    def path(self, member):
        return self.directory / ("checker.py" if member == "checker" else f"{member}.json")

    def inputs(self):
        return {key: digest(self.path(key).read_bytes()) for key in ("candidate", "source", "checker", "policy")}

    def pending(self, *, name="run", public_roles=False, max_actions=None):
        state = self.directory / f"{name}.json"
        checker, candidate, source, policy = (self.path(key) for key in ("checker", "candidate", "source", "policy"))
        options = ["--max-actions", str(max_actions)] if max_actions is not None else []
        report = cli("start", "--historical-v3", "--objective", "Check the frozen binary triangle",
                     "--initial-task-id", "w02-frozen-triangle", "--max-repairs", "0", "--state", state,
                     "--checker-id", CHECKER_ID, "--checker-source", checker, "--checker-source", source,
                     "--checker-source", policy, *options, "--check-command", sys.executable, "-B", checker,
                     candidate, source, policy)
        if report["continuation"].get("reason") == "ACTION_ALLOWANCE_EXHAUSTED":
            return state
        if public_roles:
            self._public_roles(state, report)
        else:
            run = TeamworkRun.model_validate_json(state.read_bytes())
            run = advance_until(run, kind="recheck", artifacts={str(candidate): digest(candidate.read_bytes())})
            save_teamwork_state(state, run)
        return state

    def _public_roles(self, state, report):
        for _ in range(40):
            action = report.get("next_action")
            if action is None or action["kind"] == "recheck":
                return
            if action["communication"] == "deterministic":
                report = cli("check", "--state", state)
                continue
            assert action["communication"] == "pfp", action
            constants = report["pfp_turn"]["response_schema"]["properties"]
            raw = {key: constants[key]["const"] for key in ("task_id", "attempt_id", "input_sha256")}
            answer = {"summary": "Local fixture role review", "findings": []}
            options = []
            if action["kind"] in ("build", "repair"):
                candidate = self.path("candidate")
                answer = candidate.read_text(encoding="utf-8")
                observed = TeamworkObservation(
                    action_id=action["action_id"], worker="W02 offline artifact fixture",
                    summary="Read the local candidate bytes", artifacts={str(candidate): digest(candidate.read_bytes())},
                )
                host_file = self.directory / "host-observation.json"
                host_file.write_text(observed.model_dump_json(), encoding="utf-8")
                options = ["--host-result", host_file]
            write_json(self.directory / "reply.json", {**raw, "answer": answer})
            report = cli("submit", "--state", state, "--raw-reply", self.directory / "reply.json",
                         "--worker", "W02 offline fixture seat", *options)
        raise AssertionError("Forty host or role actions did not reach the first recheck")

    def check(self, state, *, timeout=60):
        pending = cli("next", "--state", state)
        assert pending["next_action"]["kind"] == "recheck"
        cli("recheck", "--state", state, "--timeout-seconds", str(timeout))
        return cli("next", "--state", state)["verdict_record"]["triangle_evaluation"]


def check_capture(state, evaluation):
    rows = episode_rows(state)
    assert len(rows) == 1
    action_id, observation = rows[0]
    saved = json.loads(state.read_bytes())
    assert observation == next(item for item in saved["observations"] if item["action_id"] == action_id)
    actual = observation["metadata"]["checker_capture"]
    stdout, stderr = bytes.fromhex(actual["stdout_hex"]), bytes.fromhex(actual["stderr_hex"])
    assert evaluation["process"]["check_action_id"] == action_id
    assert evaluation["process"]["exit_status"] == actual["exit_code"]
    captured = digest(stdout + b"\n--- stderr ---\n" + stderr)
    assert evaluation["process"]["output_sha256"] == observation["check"]["output_sha256"] == captured
    return stdout



def pending_after_fixture_learning(state, case):
    """Use labelled fixture DDC and seat observations solely to request another real host evaluation."""
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import read_intelligence
    from omega_engine_woland.tests.teamwork_support import (
        fixture_host_observation,
        role_observation,
    )
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    ddc_source = case.directory / "fixture-ddc.json"
    write_json(ddc_source, {
        "receipt_id": "w02-offline-ddc-fixture", "timestamp_utc": "2000-01-01T00:00:00Z",
        "authority_effect": "None", "total_runs_examined": 0, "total_runs_archived": 0,
        "records": [], "blocked": [], "errors": [], "warnings": [],
    })
    run = TeamworkRun.model_validate_json(state.read_bytes())
    for _ in range(40):
        action = next_action(run)
        assert action is not None
        if action.kind == "learn":
            candidate = case.path("candidate")
            write_json(candidate, {"claim": "exists", "witness": "111", "success": False})
            result = role_observation(
                action, artifacts={**action.artifacts, str(candidate): digest(candidate.read_bytes())},
                metadata={"changed_paths": [str(candidate)]},
            )
            run = observe(run, result)
            assert next_action(run).kind == "recheck"
            save_teamwork_state(state, run)
            return
        if action.communication == "host":
            result = fixture_host_observation(action)
            if action.kind == "ddc_store" and result.intelligence is not None:
                retained = read_intelligence(ddc_source, initial_task_id=action.initial_task_id)
                program = result.ddc_program.model_copy(update={"run_path": str(ddc_source),
                                                               "source_id": retained.source_id})
                result = result.model_copy(update={"intelligence": retained, "ddc_program": program})
        else:
            result = role_observation(action)
        run = observe(run, result)
    raise AssertionError("Fixture handoff failed to reach the second pending recheck")




def reuse_host_witness(case, evaluation):
    """Register a checked section from the host run against its original terms and policy."""
    certificate = evaluation["certificate"]
    candidate = case.directory / "section-from-host.json"
    output, receipt = case.directory / "complement.json", case.directory / "transport-receipt.json"
    registry = case.directory / "operator-registry.json"
    write_json(candidate, {"claim": "exists", "witness": certificate["sections"][0]})

    def bound(path):
        return {"path": str(path), "sha256": digest(path.read_bytes())}

    recipe = {"recipe_id": "checked-host-section", "family": certificate["family"],
              "rule_id": "binary-whole-complement.v1", "source": bound(case.path("source")),
              "policy": bound(case.path("policy")), "source_candidate": bound(candidate), "checker": bound(CHECKER_PATH)}
    write_json(registry, {"schema_version": "omega.woland.checked-reuse-registry.v2", "recipes": [recipe]})
    answer = cli("reuse", "--registry", registry, "--registry-sha256", digest(registry.read_bytes()),
                 "--recipe-id", recipe["recipe_id"], "--seed", certificate["family"], "--premises", case.path("source"),
                 "--contract-sha256", recipe["policy"]["sha256"], "--output", output, "--receipt", receipt,
                 "--check-command", sys.executable, "-B", CHECKER_PATH, "{candidate}", "{source}", "{policy}")
    assert answer["ok"] is True and Path(answer["receipt"]) == receipt
    return json.loads(receipt.read_bytes())["result"], json.loads(output.read_bytes())
