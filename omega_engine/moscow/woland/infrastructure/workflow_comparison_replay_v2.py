"""Offline replay of fully attempted v2/v3 schedules, including invalid responses.

Requires a caller-held report digest. A live replay repeats deterministic
consumers of recorded responses, not a new model inference or correctness claim.
"""
import base64
from copy import deepcopy
from dataclasses import asdict
from datetime import datetime

from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine.moscow.operads.contracts.workflow_comparison_v2 import HygieneFixtureBankV2
from omega_engine.moscow.operads.contracts.workflow_comparison_v4 import WorkflowComparisonRequestV4
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider
from omega_engine_woland.use_cases.providers.completion import request_digest
from .claim_hygiene_runtime import ClaimHygieneRuntime
from .providers.openai_compat import parse_openai_compat_response
from .providers.anthropic_messages import parse_anthropic_response
from .providers.anthropic_bounded import TARIFF, usage_cost
from .providers.openrouter_bounded import BoundedOpenRouterTransport, CONTEXT_TOKENS
from .providers.generation_reconciler import GenerationReconciler
from .workflow_comparison import _bindings, _planned, _score, normalized_findings
from .workflow_comparison_v2 import (FIXTURES_V2, _summarize, validate_batch, comparison_settings, prior_accounting,
    comparison_contract, comparison_prompt, comparison_decoding, comparison_version, _anthropic_transport)


def _require(condition, code):
    if not condition:
        raise ValueError(code)


def replay_comparison_v2(directory, *, repo_root, expected_receipt_digest):
    read = lambda path: loads_strict_json(path.read_text(encoding="utf8"))
    report = read(directory / "report.json")
    claimed = report.pop("receipt_digest", None)
    _require(claimed == expected_receipt_digest and digest_bytes(canonical_bytes(report)) == claimed, "REPLAY_RECEIPT_MISMATCH")
    contract = comparison_contract(report["request"]["schema_version"])
    request = contract.model_validate_json(canonical_bytes(report["request"]))
    provider, output_limit, drivers = comparison_settings(request)
    version = comparison_version(request)
    prompt = comparison_prompt(request)
    prompt_digest = digest_bytes(prompt.encode())
    batch_size = request.batch_size
    _require(report["status"] in ("COMPLETED", "INCOMPLETE") and report["schema_version"] == version, "REPLAY_INCOMPLETE")
    if provider == Provider.ANTHROPIC:
        _require(report["prior_run"] == prior_accounting(request, repo_root), "REPLAY_PRIOR_MISMATCH")
    _require(read(directory / "request.json") == report["request"], "REPLAY_REQUEST_MISMATCH")
    raw = (repo_root / FIXTURES_V2).read_bytes()
    _require(raw == (directory / "fixtures.json").read_bytes() and digest_bytes(raw) == report["fixture_digest"], "REPLAY_FIXTURE_MISMATCH")
    bank = HygieneFixtureBankV2.model_validate_json(raw).model_dump(mode="json")
    cases = bank["cases"][:request.max_cases]
    config = report["model_configuration"]
    _require(config["driver_sources"] == {p: digest_bytes((repo_root/p).read_bytes()) for p in drivers}, "REPLAY_SOURCE_MISMATCH")
    _require(report["prompt_digest"] == prompt_digest and config["model"] == request.model and
        config["provider"] == provider.value and config["max_output_tokens"] == min(request.max_output_tokens, output_limit) and
        config["requested_output_token_ceiling"] == request.max_output_tokens and config["batch_size"] == batch_size and
        config["temperature"] == 0 and config["allow_fallbacks"] is False and config["automatic_retries"] == 0,
        "REPLAY_CONFIGURATION_MISMATCH")
    runtime = ClaimHygieneRuntime(repo_root)
    plan = _planned(runtime).candidates[0]
    bindings = {"deterministic": _bindings(runtime, plan)}
    live = request.profile == "live"
    if live:
        llm = ClaimHygieneRuntime(repo_root, scanner=lambda kind, docs: [], model=request.model,
            prompt_digest=prompt_digest, model_configuration=config)
        llm_plan = _planned(llm).candidates[0]
        bindings["llm"] = _bindings(llm, llm_plan)
    _require(canonical_bytes(bindings) == canonical_bytes(report["execution_bindings"]) and
             report["syntax_digest"] == plan.syntax_digest, "REPLAY_BINDINGS_MISMATCH")
    _require(len(report["cases"]) == len(cases) and len(report["calls"]) == ((len(cases)+batch_size-1)//batch_size)*3*int(live), "REPLAY_COVERAGE_MISMATCH")
    batches = {}
    debited = 0
    attempts = set()
    for ordinal, row in enumerate(report["calls"]):
        route = ("direct", "paper", "code")[ordinal % 3]
        offset = (ordinal//3)*batch_size
        batch = cases[offset:offset+batch_size]
        docs = {"cases": [{"case_id": c["case_id"], **{k:c[k] for k in (("paper", "code") if route == "direct" else (route,))}} for c in batch]}
        _require(row["ordinal"] == ordinal and row["route"] == route and row["case_id"] == f"batch-{offset//batch_size:03d}" and
            row["system"] == prompt and row["user"] == canonical_bytes(docs).decode("ascii"), "REPLAY_BATCH_MISMATCH")
        req = CandidateRequest(system=prompt, user=row["user"], decoding=comparison_decoding(request, docs))
        initial = {key:row[key] for key in ("ordinal", "case_id", "route", "model", "system", "user", "request_digest")}
        initial["status"] = "STARTED"
        _require(read(directory/f"call-{ordinal:03d}-request.json") == initial and row["model"] == request.model and
            row["admitted_request_digest"] == request_digest(req) and
            row["request_digest"] == digest_bytes(canonical_bytes([prompt, row["user"]])), "REPLAY_REQUEST_BINDING_MISMATCH")
        result_file = deepcopy(row)
        result_file.pop("settlement", None)
        _require(read(directory/f"call-{ordinal:03d}-result.json") == result_file, "REPLAY_CALL_FILE_MISMATCH")
        _require(row["attempt_id"] not in attempts, "REPLAY_ATTEMPT_REUSE")
        attempts.add(row["attempt_id"])
        raw_reply = base64.b64decode(row["raw_reply_base64"], validate=True)
        _require(digest_bytes(raw_reply) == row["raw_reply_digest"], "REPLAY_RESPONSE_MISMATCH")
        decoded = loads_strict_json(raw_reply.decode("utf8"))
        if isinstance(request, WorkflowComparisonRequestV4):
            _require(decoded.get("stop_reason") == "end_turn", "REPLAY_STOP_REASON_MISMATCH")
        if provider == Provider.ANTHROPIC:
            candidate = parse_anthropic_response(decoded, fallback_model=request.model, transport=row["response"]["transport"])
        else:
            candidate = parse_openai_compat_response(decoded, provider=provider, fallback_model=request.model, transport=row["response"]["transport"])
        _require(asdict(candidate) == row["response"] and candidate.model == request.model, "REPLAY_MODEL_MISMATCH")
        try:
            hits = validate_batch(loads_strict_json(candidate.content), docs, strict_fields=isinstance(request, WorkflowComparisonRequestV4))
        except (ValueError, TypeError) as error:
            hits = None
            _require(row["status"] == "INVALID_OUTPUT" and row["code"] == type(error).__name__ and
                     "hits" not in row, "REPLAY_VALIDATION_MISMATCH")
        else:
            _require(hits == row["hits"] and row["status"] == "VALID", "REPLAY_FINDINGS_MISMATCH")
        batches[(offset, route)] = hits
        liability = row.get("liability_evidence")
        if candidate.transport == "live":
            _require(liability is not None, "REPLAY_LIABILITY_MISSING")
            if provider == Provider.ANTHROPIC:
                transport = _anthropic_transport(request)(api_key="offline-replay", fetch=lambda headers:liability["model_snapshot"],
                    clock=lambda:datetime.fromisoformat(TARIFF["verified_at_utc"]))
                input_bound = 200000
                _require(liability["tariff"] == TARIFF and liability["usage_cost_observation"] == usage_cost(raw_reply,config["max_output_tokens"]), "REPLAY_TARIFF_MISMATCH")
            else:
                transport = BoundedOpenRouterTransport(api_key="offline-replay", max_tokens=config["max_output_tokens"],
                    fetch=lambda url: liability["endpoint_snapshot"])
                input_bound = CONTEXT_TOKENS
            bound = transport.maximum_liability(provider, request.model, req, config["max_output_tokens"], None)
            _require(bound == row["budget_receipt"]["cost_microusd"] == liability["maximum_liability_microusd"] and
                transport._body(provider, request.model, req, config["max_output_tokens"]) == liability["wire_body"] and
                candidate.input_tokens <= input_bound and candidate.output_tokens <= config["max_output_tokens"], "REPLAY_LIABILITY_MISMATCH")
        settlement = row.get("settlement", {})
        record = settlement.get("reconciliation", {})
        if record.get("status") == "RECONCILED":
            _require(read(directory/f"call-{ordinal:03d}-settlement.json") == settlement, "REPLAY_SETTLEMENT_MISMATCH")
            data = settlement["provider_receipt"]["data"]
            billed = GenerationReconciler().parse_micro_usd(data["total_cost"])
            _require(data["id"] == candidate.generation_id == record["generation_id"] and
                billed == record["billed_cost_micro_usd"] and billed <= row["budget_receipt"]["cost_microusd"], "REPLAY_COST_MISMATCH")
            debited += billed
        else:
            debited += row["budget_receipt"]["cost_microusd"]
    for index, (case, row) in enumerate(zip(cases, report["cases"], strict=True)):
        _require(read(directory/(case["case_id"]+".json")) == row and all(row[k] == case[k] for k in ("case_id", "category", "expected")), "REPLAY_CASE_MISMATCH")
        if live:
            offset = index//batch_size*batch_size
            _require(row["call_ordinals"] == {route:index//batch_size*3+i for i, route in enumerate(("direct", "paper", "code"))}, "REPLAY_CALL_BINDING_MISMATCH")
            direct_hits = batches[offset, "direct"]
            direct = None if direct_hits is None else runtime.report(runtime.replacements(direct_hits[case["case_id"]]))
            def scanner(kind, docs):
                _require(docs == case[kind], "REPLAY_INPUT_MISMATCH")
                if batches[offset, kind] is None:
                    raise ValueError("BATCH_SCANNER_BINDING_UNAVAILABLE")
                return batches[offset, kind][case["case_id"]]
            executor = ClaimHygieneRuntime(repo_root, scanner=scanner, model=request.model,
                prompt_digest=prompt_digest, model_configuration=config)
            composed = executor.run(case["paper"], case["code"], workflow=llm_plan.workflow)
        else:
            direct = runtime.direct(case["paper"], case["code"])
            composed = runtime.run(case["paper"], case["code"], workflow=plan.workflow)
        recorded = deepcopy(row["composed"])
        for value in (recorded, composed):
            if value.get("native_binary"):
                value["native_binary"].pop("path", None)
        _require(canonical_bytes(direct) == canonical_bytes(row["direct"]) and canonical_bytes(composed) == canonical_bytes(recorded), "REPLAY_EXECUTION_MISMATCH")
        evaluation = {"status":"INCOMPLETE"}
        try:
            if direct is not None:
                evaluation["direct_score"] = _score(normalized_findings(direct), case["expected"])
            else:
                evaluation["direct_failure"] = "BATCH_RESULT_UNAVAILABLE"
            if composed["status"] == "COMPLETED":
                evaluation["composed_score"] = _score(normalized_findings(composed["output"]), case["expected"])
            else:
                evaluation["composed_failure"] = composed["native_run"]["refusal"]
            if direct is not None and composed["status"] == "COMPLETED":
                evaluation.update(status="COMPLETED", agreement=normalized_findings(direct) == normalized_findings(composed["output"])
                    and direct["status"] == composed["output"]["status"])
        except (ValueError, TypeError, RuntimeError) as error:
            evaluation["code"] = type(error).__name__
        fields = ("status", "direct_score", "composed_score", "direct_failure", "composed_failure", "agreement", "code")
        _require({k:row[k] for k in fields if k in row} == evaluation, "REPLAY_SCORE_MISMATCH")
    summary = deepcopy(report)
    _summarize(summary, cases)
    _require(summary == report, "REPLAY_SUMMARY_MISMATCH")
    _require(report["status"] == ("COMPLETED" if report["completed_pairs"] == len(cases) else "INCOMPLETE"), "REPLAY_STATUS_MISMATCH")
    if live:
        _require(report["budget"]["spent_microusd"] == debited <= request.max_cost_microusd and
                 len(report["calls"]) <= request.max_calls, "REPLAY_BUDGET_MISMATCH")
    if provider == Provider.ANTHROPIC:
        prior = report["prior_run"]
        _require(report["aggregate_budget"] == {"attempts":prior["attempts"]+len(report["calls"]),
            "ledger_debit_microusd":prior["retained_reservations_microusd"]+debited,
            "attempt_limit":120, "limit_microusd":25000000}, "REPLAY_AGGREGATE_BUDGET_MISMATCH")
        observations = [r.get("liability_evidence",{}).get("usage_cost_observation") for r in report["calls"]]
        observed = [o for o in observations if o is not None]
        _require(report["cost_observation"] == {"status":"USAGE_PRICED_NOT_INVOICE_SETTLED",
            "observed_calls":len(observed), "unobserved_calls":len(report["calls"])-len(observed),
            "cost_microusd":sum(o["cost_microusd"] for o in observed)}, "REPLAY_COST_OBSERVATION_MISMATCH")
    return {"status": "REPLAYED", "cases": len(cases), "calls": len(report["calls"]),
            "completed_pairs":report["completed_pairs"], "validation_failures":sum(r["status"] == "INVALID_OUTPUT" for r in report["calls"]),
            "attempt_schedule_complete":True,
            "authority_effect": "None", "admission": "Unadmitted", "model_inference_repeated": False}
