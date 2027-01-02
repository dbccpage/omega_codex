"""Real Woland/PFP/Providers code with explicit synthetic wire replies; no LLM.

Workflow completion and typed prose remain unverified. Finite acceptance uses
an independently injected calculation, never a scripted transport's PASS flag.
"""

import hashlib
import json
import sys
import tempfile

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPromptTemplate, PfpTaskPrompt
from omega_engine_pfp.use_cases.pfp_prompt import PreparePfpTaskTurnUseCase
from omega_engine_pfp.use_cases.pfp_proposal import CheckPfpTaskTurnUseCase
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider
from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
from omega_engine_woland.infrastructure.teamwork_file_host import file_text_executor
from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
)
from omega_engine_woland.infrastructure.teamwork_openrouter import OpenRouterTeamworkExecutor
from omega_engine_woland.infrastructure.teamwork_retinue import (
    create_teamwork_run as _create_teamwork_run,
)
from omega_engine_woland.tests.teamwork_support import advance_until, submit_role
from omega_engine_woland.use_cases.teamwork import drive_teamwork

MODEL = "fixture/typed-task"


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def create_teamwork_run(*args, **kwargs):
    kwargs.setdefault("acceptance_check", bind_acceptance("integration.fixture.v1",
        (sys.executable, "-c", "raise SystemExit(0)")))
    kwargs.setdefault("historical_v3", True)
    return _create_teamwork_run(*args, **kwargs)


def complete_task_turn(gateway, source, *, attempt_id, system, provider, model,
                       judges=(), require_checker=False):
    """Exercise existing prepare/provider/check ports with injected finite judges."""
    if type(require_checker) is not bool:
        raise ValueError("CHECKER_REQUIRED_MUST_BE_BOOLEAN")
    if require_checker and not judges:
        raise ValueError("UNREGISTERED_CHECKER_ID")
    prompt = PreparePfpTaskTurnUseCase().execute(
        PfpPromptTemplate(system, "[USER PROMPT]", {}), source, attempt_id)
    result = gateway.complete_result(CandidateRequest(system=prompt.system, user=prompt.user),
                                    provider=provider, model=model)
    if not isinstance(result, Ok):
        return result
    outcome = result.value
    checked = CheckPfpTaskTurnUseCase().execute(source, prompt,
        outcome.candidate.content.encode("utf-8"), judges=judges, require_checker=require_checker)
    return Ok((outcome, checked))


class ScriptedWire:
    provenance = "synthetic-integration"

    def __init__(self, answer):
        self.answer, self.calls = answer, []
        self.synthetic_cost = None

    def __call__(self, provider, model, request):
        self.calls.append((provider, model, request))
        public = json.loads(request.user)
        completion = {
            "task_id": public["task_id"], "attempt_id": public["attempt_id"],
            "input_sha256": public["input_sha256"], "answer": self.answer(public),
        }
        return json.dumps({
            "id": "synthetic-" + str(len(self.calls)), "model": model,
            "choices": [{"message": {"content": json.dumps(completion)}}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 10,
                **({"cost": self.synthetic_cost} if self.synthetic_cost is not None else {})},
        }).encode()


def gateway(wire, *, action=None, root=None):
    # No vendor is contacted and no financial guarantee is inferred from a fixture.
    base = unbudgeted_gateway(
        provider=Provider.OPENROUTER, model=MODEL, transport=wire, max_output_tokens=256,
    )
    if action is None:
        return base
    from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway

    if hasattr(wire, "synthetic_cost"):
        wire.synthetic_cost = "0.000001"
    return EstimatedBudgetGateway(base, model=MODEL,
        price={"catalog_sha256": "explicit-synthetic-price", "row": {"id": MODEL,
            "pricing": {"prompt": "0.000000001", "completion": "0.000000001"}}},
        limit_microusd=50000, max_calls=42, accounting_path=root / "budget.sqlite3",
        run_id=action.run_id, objective_sha256=hashlib.sha256(action.objective.encode()).hexdigest(),
        max_output_tokens=256)


def test_literal_configuration_values_survive_the_typed_task_projection(tmp_path):
    from omega_engine_woland.use_cases.teamwork import next_action

    objective = 'Create exactly this config: ```json\n{"port":8080,"display_name":"nontrivial-service"}\n```'
    wire = ScriptedWire(lambda _: '{"port":8080,"display_name":"nontrivial-service"}')
    pending = next_action(advance_until(create_teamwork_run(objective), kind="build"))
    observed = OpenRouterTeamworkExecutor(gateway(wire, action=pending, root=tmp_path), MODEL)(pending)
    assert not observed.blocked
    assert json.loads(wire.calls[0][2].user)["input"]["prompt"] == objective


def test_invalid_utf8_completion_retains_wire_and_blocks_consumption(tmp_path):
    from omega_engine_woland.use_cases.teamwork import next_action

    class InvalidUnicodeWire:
        provenance = "synthetic-integration"
        calls = 0

        def __call__(self, provider, model, request):
            self.calls += 1
            return json.dumps({
                "id": "synthetic-surrogate", "model": model,
                "choices": [{"message": {"content": "\ud800"}}],
            }).encode()

    wire = InvalidUnicodeWire()
    pending = next_action(advance_until(create_teamwork_run("Propose a config."), kind="build"))
    observed = OpenRouterTeamworkExecutor(gateway(wire, action=pending, root=tmp_path), MODEL, max_reply_repairs=0)(pending)
    assert wire.calls == 1
    assert observed.blocked and not observed.content
    assert observed.metadata["failure_code"] in ("INVALID_COMPLETION_UTF8", "PROVIDER_RESPONSE_NON_SCALAR_TEXT")
    assert observed.metadata["raw_reply_base64"]
    assert observed.metadata["attempt_id"]


def test_shared_backend_build_review_and_host_file_application(tmp_path):
    def answer(public):
        if public["input"]["context"]["kind"] == "review":
            return {"summary": "Synthetic review observed the proposed artifact.", "findings": []}
        if public["input"]["context"]["kind"] == "learn":
            program = public["input"]["context"]["ddc_program"]
            return {"summary": "Synthetic proposed learning.", "findings": [],
                "lessons": ["Retain the exact candidate and bindings."],
                "consumed_ddc_root": program["binding"]["semantic_ddc_root"],
                "consumed_procedure_sha256": hashlib.sha256(json.dumps(program["binding"],
                    sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()}
        return "def add(a, b):\n    return a + b\n"

    wire = ScriptedWire(answer)
    output = tmp_path / "proposal.py"
    run = create_teamwork_run("Propose an addition function.", executor="openrouter")
    from omega_engine_woland.use_cases.teamwork import next_action
    remote = OpenRouterTeamworkExecutor(gateway(wire, action=next_action(run), root=tmp_path), MODEL)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    live = {"run": run}
    run = drive_teamwork(run, file_text_executor(remote, output,
        run_reader=lambda: live["run"], ddc_output_dir=tmp_path / "native"),
        checkpoint=lambda updated: live.update(run=updated))
    assert run.work_status == "completed"
    # Since #1628 the host check alone decides: the file host's recheck ran on
    # the final candidate and exited 0. Evidence about those bytes only.
    assert run.evidence_verdict == "CHECK_PASSED"
    assert run.verdict_record["decided_by"] == "host_check"
    assert run.verdict_record["exit_status"] == 0
    assert output.read_text() == "def add(a, b):\n    return a + b\n"
    assert run.retinue_coverage["complete"]
    model_turns = [item for item in run.observations
                   if item.metadata.get("execution_kind") == "pfp"]
    assert len(wire.calls) == len(model_turns)
    assert len({item.metadata["pfp"]["binding"]["attempt_id"] for item in model_turns}) == len(model_turns)
    # Hella is deterministic. Every other required role and the post-learning
    # review must contribute actual checked turns, rather than a stale count.
    assert set(run.retinue_coverage["required"]) - {"hella"} <= {
        item.metadata["role_id"] for item in model_turns}
    assert any(item.metadata.get("role_id") == "koroviev" and
               item.metadata.get("pfp") for item in model_turns)
    for observation in (item for item in run.observations if item.metadata.get("execution_kind") == "pfp"):
        checked = observation.metadata["pfp"]
        assert checked["schema_valid"] is True
        assert checked["status"] == "PROVIDER_COMPLETED"
        assert checked["evidence_grade"] == "UNVERIFIED"
        assert observation.metadata["transport"] == "synthetic-integration"
        assert observation.metadata["cost_usd"] == 0.000001
    assert any(item.metadata.get("applied_by") == "Python file host" for item in model_turns)


@pytest.mark.parametrize("answer,accepted", [([28, 41], True), ([28, 40], False)])
def test_real_provider_parser_and_pfp_route_preserve_independent_finite_check(answer, accepted):
    source = PfpTaskPrompt(
        "matrix-vector", "Multiply the supplied integer matrix and vector.",
        {"matrix": [[2, -3], [5, 7]], "vector": [11, -2], "expected_answer": "PRIVATE"},
        {"type": "array", "items": {"type": "integer"}, "minItems": 2, "maxItems": 2},
    )
    wire = ScriptedWire(lambda _: answer)
    result = complete_task_turn(
        gateway(wire), source, attempt_id="first", system="Solve the supplied task.",
        provider=Provider.OPENROUTER, model=MODEL,
        judges=[("matrix-vector", lambda case, candidate: (
            candidate == [sum(a * b for a, b in zip(row, case["vector"])) for row in case["matrix"]],
            "Recomputed every integer product and sum.",
        ))], require_checker=True,
    )
    assert isinstance(result, Ok)
    outcome, checked = result.value
    assert len(wire.calls) == 1
    assert "PRIVATE" not in outcome.admitted.request.system + outcome.admitted.request.user
    assert checked["schema_valid"] is True
    assert checked["status"] == ("HOST_ACCEPTED" if accepted else "PROVIDER_COMPLETED")
    assert checked["failure_class"] == ("NONE" if accepted else "CERTIFICATE")


def test_invalid_task_schema_stops_before_provider_admission():
    source = PfpTaskPrompt("invalid", "Inspect input.", {}, {"$ref": "https://invalid.example/schema"})
    wire = ScriptedWire(lambda _: "unused")
    with pytest.raises(ValueError, match="EXTERNAL_SCHEMA_REFERENCE"):
        complete_task_turn(
            gateway(wire), source, attempt_id="first", system="Inspect input.",
            provider=Provider.OPENROUTER, model=MODEL,
        )
    assert wire.calls == []


@pytest.mark.parametrize("required,reason", [(True, "UNREGISTERED_CHECKER_ID"), (1, "MUST_BE_BOOLEAN")])
def test_missing_or_invalid_required_checker_stops_before_provider_admission(required, reason):
    wire = ScriptedWire(lambda _: "unused")
    source = PfpTaskPrompt("checked-task", "Inspect input.", {}, {"type": "string"})
    with pytest.raises(ValueError, match=reason):
        complete_task_turn(
            gateway(wire), source, attempt_id="first", system="Inspect input.",
            provider=Provider.OPENROUTER, model=MODEL, require_checker=required,
        )
    assert wire.calls == []


def test_pfp_task_prepare_check_and_woland_review_consumption():
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation, next_action, observe

    run = advance_until(create_teamwork_run("Review the proposed addition function."), kind="build")
    run = submit_role(run, content="def add(a, b): return a + b")
    review = next_action(run)
    task = PfpTaskPrompt(
        review.action_id, review.objective, {"candidate": review.candidate},
        {
            "type": "object", "properties": {
                "summary": {"type": "string"}, "findings": {"type": "array", "items": {"type": "string"}},
            }, "required": ["summary", "findings"], "additionalProperties": False,
        },
    )
    prepared = PreparePfpTaskTurnUseCase().execute(
        PfpPromptTemplate("Review the supplied task.", "[USER PROMPT]", {}), task, "review-1",
    )
    public = json.loads(prepared.user)
    # Explicit synthetic handoff; this is a delegation/consumption check, not an IDE trial.
    reply = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
    reply["answer"] = {"summary": "Synthetic review of supplied candidate.", "findings": []}
    raw_reply = json.dumps(reply).encode("utf-8")
    checked = CheckPfpTaskTurnUseCase().execute(task, prepared, raw_reply)
    assert checked["schema_valid"] is True and checked["evidence_grade"] == "UNVERIFIED"
    # A valid PFP result for another profile cannot replace this role's bound turn.
    with pytest.raises(ValueError, match="PFP_"):
        observe(run, TeamworkObservation(
            action_id=review.action_id, worker="synthetic-pfp-handoff",
            summary=checked["answer"]["summary"], findings=tuple(checked["answer"]["findings"]),
            metadata={"pfp": checked, "role_id": review.role_id},
        ))
    run = submit_role(run)
    assert run.work_status == "pending_host" and run.evidence_verdict == "OPEN_RESIDUAL"

    changed_task = PfpTaskPrompt(
        task.challenge, task.task_text, {"candidate": review.candidate + " # changed"}, task.answer_schema,
    )
    changed = CheckPfpTaskTurnUseCase().execute(changed_task, prepared, raw_reply)
    assert changed["schema_valid"] is False
    assert changed["reason"] == "PREPARED_TASK_INPUT_MISMATCH"

def test_actual_pfp_refusal_enters_eis_as_candidate_only(tmp_path):
    from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import (
        PharmacyCatalogRepository,
    )
    from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
        filesystem_catalog_bytes,
    )
    from omega_engine_woland.infrastructure.estates.oeeis_immune import OeeisImmuneAdapter

    source = PfpTaskPrompt("immune-control", "Return an integer proposal.", {}, {"type": "integer"})
    wire = ScriptedWire(lambda _: "not an integer")
    result = complete_task_turn(
        gateway(wire), source, attempt_id="bad-shape", system="Complete the supplied task.",
        provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(result, Ok) and len(wire.calls) == 1
    checked = result.value[1]
    assert checked["schema_valid"] is False
    failure = "PFP_" + checked["failure_class"] + ": raw=" + checked["raw_reply_sha256"]
    adapter = OeeisImmuneAdapter(tmp_path)
    candidates = adapter.record_candidates([failure], run_id="synthetic-pfp-run", task_id="immune-control")
    assert isinstance(candidates, Ok) and len(candidates.value) == 1
    catalog = PharmacyCatalogRepository(
        tmp_path, byte_source=filesystem_catalog_bytes
    ).load_catalog()
    candidate = catalog["antibodies"][candidates.value[0]]
    assert candidate["target_pattern"] == failure
    assert candidate["pharmacy_status"] == "candidate" and candidate["authority_effect"] == "None"
    assert adapter.admitted_guidance().unwrap().lines == ()
