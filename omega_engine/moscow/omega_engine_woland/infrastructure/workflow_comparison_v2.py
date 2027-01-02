"""Two-case batch experiment with native per-case composition and hard reservations."""
from __future__ import annotations

from dataclasses import asdict
from pathlib import Path

from omega_engine.moscow.operads.contracts.claim_hygiene_v1 import validate_value
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine.moscow.operads.contracts.workflow_comparison_v2 import HygieneFixtureBankV2, WorkflowComparisonRequestV2
from omega_engine.moscow.operads.contracts.workflow_comparison_v3 import WorkflowComparisonRequestV3
from omega_engine.moscow.operads.contracts.workflow_comparison_v4 import WorkflowComparisonRequestV4, batch_response_format
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from omega_engine_woland.domain.providers.types import Provider, DecodingParamsV1
from .claim_hygiene_runtime import ClaimHygieneRuntime
from .providers.generation_reconciler import GenerationReconciler
from .providers.openrouter_bounded import OUTPUT_TOKENS
from .workflow_comparison import PROMPT, ComparisonStopped, _Calls, _bindings, _planned, _score, _write, normalized_findings

FIXTURES_V2 = "omega_engine_operads/catalog/claim_hygiene_pilot_v2.json"
BATCH_PROMPT = ("The input contains an ordered cases array, with independent case_id and paper/code maps. "
    "Return one JSON object mapping every supplied case_id to its findings array, including empty arrays. "
    "Keep cases independent; a hedge in one case does not affect another. No Markdown fences. "
    "The array rules below apply to EACH object's value.\n" + PROMPT)
BATCH_PROMPT_DIGEST = digest_bytes(BATCH_PROMPT.encode())
DRIVERS = (
    "omega_engine_woland/infrastructure/workflow_comparison_v2.py",
    "omega_engine_woland/infrastructure/workflow_comparison.py",
    "omega_engine_woland/infrastructure/providers/openrouter_bounded.py",
    "omega_engine_woland/infrastructure/providers/openai_compat.py",
    "omega_engine_woland/infrastructure/providers/http.py",
    "omega_engine_woland/infrastructure/providers/gateway.py",
    "omega_engine_woland/infrastructure/providers/generation_reconciler.py",
    "omega_engine_woland/infrastructure/providers/budget_ledger.py",
    "omega_engine_woland/use_cases/providers/completion.py",
    "omega_engine_woland/domain/providers/budget.py",
    "omega_engine_woland/domain/providers/allowlist.py",
    "omega_engine/moscow/operads/contracts/workflow_comparison_v1.py",
    "omega_engine/moscow/operads/contracts/workflow_comparison_v2.py",
)


def comparison_contract(version):
    return {"oeop.workflow-comparison-request.v2":WorkflowComparisonRequestV2,
        "oeop.workflow-comparison-request.v3":WorkflowComparisonRequestV3,
        "oeop.workflow-comparison-request.v4":WorkflowComparisonRequestV4}[version]


def comparison_prompt(request):
    if isinstance(request, WorkflowComparisonRequestV4):
        return ("Return only a JSON object mapping every supplied case_id to its findings array, including empty arrays. "
            "Keep the supplied cases independent. No Markdown fences or commentary. "
            + PROMPT.replace("Return only a JSON array of lexical findings with keys", "Each lexical finding has keys"))
    return BATCH_PROMPT


def comparison_decoding(request, documents):
    return DecodingParamsV1(temperature=0, allow_fallbacks=False,
        response_format=batch_response_format(documents) if isinstance(request, WorkflowComparisonRequestV4) else None)


def comparison_version(request):
    return request.schema_version.replace("-request", "")


def comparison_settings(request):
    if isinstance(request, WorkflowComparisonRequestV4):
        provider, limit, drivers = comparison_settings(WorkflowComparisonRequestV3(
            run_id=request.run_id, prior_report=request.prior_report, prior_receipt_digest=request.prior_receipt_digest))
        return provider, limit, drivers + (
            "omega_engine/moscow/operads/contracts/workflow_comparison_v4.py",
            "omega_engine_woland/infrastructure/providers/anthropic_structured_bounded.py")
    if isinstance(request, WorkflowComparisonRequestV3):
        from .providers.anthropic_bounded import PILOT_OUTPUT_TOKENS
        return Provider.ANTHROPIC, PILOT_OUTPUT_TOKENS, DRIVERS + (
            "omega_engine/moscow/operads/contracts/workflow_comparison_v3.py",
            "omega_engine_woland/infrastructure/providers/anthropic_bounded.py",
            "omega_engine_woland/infrastructure/providers/anthropic_messages.py",
            "omega_engine_woland/infrastructure/providers/credential_source.py",
            "omega_engine_woland/infrastructure/providers/model_registry_v1.json",
            "omega_engine_woland/domain/providers/model_registry.py")
    return Provider.OPENROUTER, OUTPUT_TOKENS, DRIVERS


def prior_accounting(request, repo_root):
    if not isinstance(request, WorkflowComparisonRequestV3):
        return None
    path = (repo_root / request.prior_report).resolve()
    if Path(request.prior_report).is_absolute() or not path.is_relative_to(repo_root.resolve()):
        raise ComparisonStopped("PRIOR_REPORT_PATH_INVALID")
    raw = path.read_bytes()
    if len(raw) > 8_000_000:
        raise ComparisonStopped("PRIOR_REPORT_TOO_LARGE")
    prior = loads_strict_json(raw.decode("utf8"))
    if isinstance(request, WorkflowComparisonRequestV4):
        digest = prior.pop("receipt_digest", None)
        if (digest != request.prior_receipt_digest or digest_bytes(canonical_bytes(prior)) != digest or
                prior.get("schema_version") != "oeop.workflow-comparison.v3"):
            raise ComparisonStopped("PRIOR_REPORT_CUSTODY_INVALID")
        ancestor = prior_accounting(WorkflowComparisonRequestV3.model_validate_json(canonical_bytes(prior["request"])), repo_root)
        attempts = ancestor["attempts"] + prior["calls_attempted"]
        debit = ancestor["retained_reservations_microusd"] + prior["budget"]["spent_microusd"]
        if (prior["prior_run"] != ancestor or len(prior["calls"]) != prior["calls_attempted"] or
                prior["aggregate_budget"] != {"attempts":attempts, "ledger_debit_microusd":debit,
                    "attempt_limit":120,"limit_microusd":25000000} or attempts != 76 or debit != 16696768):
            raise ComparisonStopped("PRIOR_REPORT_ACCOUNTING_INVALID")
        if request.max_calls + attempts > 120 or request.max_cost_microusd + debit > 25000000:
            raise ComparisonStopped("AGGREGATE_PILOT_BUDGET_EXCEEDED")
        return {"report":request.prior_report,"receipt_digest":digest,"attempts":attempts,
            "retained_reservations_microusd":debit,"model":prior["request"]["model"],"ancestor":ancestor}
    digest = prior.pop("receipt_digest", None)
    if (digest != request.prior_receipt_digest or digest_bytes(canonical_bytes(prior)) != digest or
            prior.get("schema_version") != "oeop.workflow-comparison.v2" or
            prior.get("status") != "INCOMPLETE" or prior.get("completed_pairs") != 0 or
            prior.get("calls_attempted") != len(prior.get("calls", []))):
        raise ComparisonStopped("PRIOR_REPORT_CUSTODY_INVALID")
    attempts = prior["calls_attempted"]
    debit = prior["budget"]["spent_microusd"]
    if (type(debit) is not int or debit < 0 or request.max_calls + attempts > 120 or
            request.max_cost_microusd + debit > 25_000_000):
        raise ComparisonStopped("AGGREGATE_PILOT_BUDGET_EXCEEDED")
    return {"report":request.prior_report, "receipt_digest":digest, "attempts":attempts,
            "retained_reservations_microusd":debit, "model":prior["request"]["model"]}


def validate_batch(value, documents, *, strict_fields=False):
    cases = {case["case_id"]: case for case in documents["cases"]}
    if type(value) is not dict or set(value) != set(cases):
        raise ValueError("BATCH_CASE_IDENTITIES_INVALID")
    for case_id, hits in value.items():
        validate_value("hits", hits)
        if strict_fields and any(set(hit) != {"gate", "severity", "path", "line", "message"} for hit in hits):
            raise ValueError("BATCH_FINDING_FIELDS_INVALID")
        paths = set(cases[case_id].get("paper", {})) | set(cases[case_id].get("code", {}))
        if any(hit["path"] not in paths for hit in hits):
            raise ValueError("BATCH_FINDING_PATH_INVALID")
    return value


def _anthropic_transport(request):
    if isinstance(request, WorkflowComparisonRequestV4):
        from .providers.anthropic_structured_bounded import StructuredBoundedAnthropicTransport
        return StructuredBoundedAnthropicTransport
    from .providers.anthropic_bounded import BoundedAnthropicTransport
    return BoundedAnthropicTransport


def _gateway(request, directory, env_file):
    """Refuse live dispatch outside PFP; see ``workflow_comparison._live_gateway``."""
    raise ComparisonStopped("PFP_MEDIATION_REQUIRED")


def _summarize(report, cases):
    complete = [row for row in report["cases"] if row["status"] == "COMPLETED"]
    report.update(completed_pairs=len(complete), agreements=sum(row["agreement"] for row in complete),
        calls_attempted=len(report["calls"]),
        unattempted_cases=[case["case_id"] for case in cases if case["case_id"] not in {r["case_id"] for r in report["cases"]}])
    report["routes"] = {}
    for route in ("direct", "composed"):
        scores = [row[route + "_score"] for row in report["cases"] if route + "_score" in row]
        tp, fp, fn = (sum(s[key] for s in scores) for key in ("true_positive", "false_positive", "false_negative"))
        report["routes"][route] = dict(scored_cases=len(scores), unscored_cases=len(cases)-len(scores),
            true_positive=tp, false_positive=fp, false_negative=fn,
            precision=tp/(tp+fp) if tp+fp else (1.0 if scores and not fn else None),
            recall=tp/(tp+fn) if tp+fn else (1.0 if scores else None))


def _reconcile(calls, gateway, directory):
    fetch = getattr(gateway.transport, "generation_receipt", None)
    reconciler = GenerationReconciler(gateway.policy.budget)
    for row in calls.records:
        candidate = row.get("response", {})
        generation = candidate.get("generation_id")
        if not fetch or not generation or not row.get("budget_receipt"):
            continue
        evidence = {"attempt_id": row["attempt_id"], "generation_id": generation}
        try:
            raw = fetch(generation)
            evidence["provider_receipt"] = raw
            evidence["reconciliation"] = asdict(reconciler.reconcile(raw,
                precharge_micro_usd=row["budget_receipt"]["cost_microusd"],
                expected_generation_id=generation, attempt_id=row["attempt_id"]))
        except Exception as error:
            evidence.update(status="UNRECONCILED", code=type(error).__name__)
        row["settlement"] = evidence
        _write(directory / f"call-{row['ordinal']:03d}-settlement.json", evidence)


def compare_workflow_v2(request, *, repo_root: Path, output_directory: Path, gateway=None, env_file=None):
    contract = comparison_contract(request.schema_version)
    request = contract.model_validate_json(request.model_dump_json())
    provider, output_limit, drivers = comparison_settings(request)
    prompt = comparison_prompt(request)
    prompt_digest = digest_bytes(prompt.encode())
    batch_size = request.batch_size
    directory = output_directory.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    raw = (repo_root / FIXTURES_V2).read_bytes()
    bank = HygieneFixtureBankV2.model_validate_json(canonical_bytes(loads_strict_json(raw.decode("utf8"))))
    cases = bank.model_dump(mode="json")["cases"][:request.max_cases]
    _write(directory / "request.json", request.model_dump(mode="json"))
    (directory / "fixtures.json").write_bytes(raw)
    pins = {path: digest_bytes((repo_root / path).read_bytes()) for path in drivers}
    def check_drivers():
        if any(digest_bytes((repo_root / path).read_bytes()) != pin for path, pin in pins.items()):
            raise ComparisonStopped("COMPARISON_IMPLEMENTATION_CHANGED")
    config = {"provider": provider.value, "model": request.model, "requested_output_token_ceiling": request.max_output_tokens,
        "max_output_tokens": min(request.max_output_tokens, output_limit), "temperature": 0,
        "allow_fallbacks": False, "automatic_retries": 0, "batch_size": batch_size, "driver_sources": pins}
    report = {"schema_version": comparison_version(request), "authority_effect": "None", "admission": "Unadmitted",
        "request": request.model_dump(mode="json"), "fixture_digest": digest_bytes(raw), "prompt_digest": prompt_digest,
        "protocol": f"{batch_size} independent cases per request; one direct and two composed batch requests. Per-case native merging/reporting.",
        "model_configuration": config, "expected_cases": len(cases), "status": "INCOMPLETE", "cases": [], "calls": []}
    calls = None
    try:
        prior = prior_accounting(request, repo_root)
        if prior is not None:
            report["prior_run"] = prior
        runtime = ClaimHygieneRuntime(repo_root)
        plan = _planned(runtime)
        report["syntax_digest"] = plan.candidates[0].syntax_digest
        report["execution_bindings"] = {"deterministic": _bindings(runtime, plan.candidates[0])}
        if request.profile == "live":
            gateway = _gateway(request, directory, env_file) if gateway is None else gateway
            if (gateway.policy is None or gateway.policy.budget.limit_microusd > request.max_cost_microusd or
                    gateway.policy.max_output_tokens > config["max_output_tokens"] or
                    gateway.policy.budget.spent_microusd or gateway.policy.budget.pending_attempts()):
                raise ComparisonStopped("HARD_BUDGET_REQUIRED")
            calls = _Calls(request, gateway, directory, prompt=prompt,
                validate_hits=lambda value, docs:validate_batch(value, docs, strict_fields=isinstance(request, WorkflowComparisonRequestV4)),
                provider=provider,
                decoding=lambda docs:comparison_decoding(request, docs))
            llm = ClaimHygieneRuntime(repo_root, scanner=lambda kind, docs: [], model=request.model,
                prompt_digest=prompt_digest, model_configuration=config)
            llm_plan = _planned(llm)
            if llm_plan.candidates[0].syntax_digest != report["syntax_digest"]:
                raise ComparisonStopped("SYNTAX_BINDING_MISMATCH")
            report["execution_bindings"]["llm"] = _bindings(llm, llm_plan.candidates[0])
        stop = None
        for offset in range(0, len(cases), batch_size):
            check_drivers()
            batch = cases[offset:offset+batch_size]
            results, refs = {}, {}
            if calls:
                # Guard the complete batch before any provider dispatch.
                for case in batch:
                    runtime.direct(case["paper"], case["code"])
                for route in ("direct", "paper", "code"):
                    documents = {"cases": [{"case_id": c["case_id"], **{kind: c[kind] for kind in
                        (("paper", "code") if route == "direct" else (route,))}} for c in batch]}
                    before = len(calls.records)
                    try:
                        results[route] = calls.scan(f"batch-{offset//batch_size:03d}", route, documents)
                    except ComparisonStopped as error:
                        results[route] = None
                        if str(error) != "MODEL_OUTPUT_INVALID":
                            stop = str(error)
                    refs[route] = before if len(calls.records) > before else None
                    if stop:
                        break
            for case in batch:
                row = {"case_id": case["case_id"], "category": case["category"], "expected": case["expected"],
                    "status": "INCOMPLETE", "call_ordinals": dict(refs)}
                report["cases"].append(row)
                try:
                    check_drivers()
                    if calls is None:
                        direct = runtime.direct(case["paper"], case["code"])
                        composed = runtime.run(case["paper"], case["code"], workflow=plan.candidates[0].workflow)
                    else:
                        direct = (runtime.report(runtime.replacements(results["direct"][case["case_id"]]))
                            if results.get("direct") is not None else None)
                        def scanner(kind, docs):
                            check_drivers()
                            if docs != case[kind] or results.get(kind) is None:
                                raise ValueError("BATCH_SCANNER_BINDING_UNAVAILABLE")
                            return results[kind][case["case_id"]]
                        llm = ClaimHygieneRuntime(repo_root, scanner=scanner, model=request.model,
                            prompt_digest=prompt_digest, model_configuration=config)
                        composed = llm.run(case["paper"], case["code"], workflow=llm_plan.candidates[0].workflow)
                    row.update(direct=direct, composed=composed)
                    if direct is not None:
                        row["direct_score"] = _score(normalized_findings(direct), case["expected"])
                    else:
                        row["direct_failure"] = "BATCH_RESULT_UNAVAILABLE"
                    if composed["status"] == "COMPLETED":
                        row["composed_score"] = _score(normalized_findings(composed["output"]), case["expected"])
                    else:
                        row["composed_failure"] = composed["native_run"]["refusal"]
                    if direct is not None and composed["status"] == "COMPLETED":
                        row.update(status="COMPLETED", agreement=normalized_findings(direct) == normalized_findings(composed["output"])
                            and direct["status"] == composed["output"]["status"])
                except (ValueError, TypeError, RuntimeError) as error:
                    row["code"] = type(error).__name__
                finally:
                    _write(directory / (case["case_id"] + ".json"), row)
            if stop:
                raise ComparisonStopped(stop)
        if all(row["status"] == "COMPLETED" for row in report["cases"]):
            report["status"] = "COMPLETED"
    except Exception as error:
        report["stop_code"] = str(error) if isinstance(error, ComparisonStopped) else type(error).__name__
    if calls is not None:
        _reconcile(calls, gateway, directory)
        report["calls"] = calls.records
        pending = list(gateway.policy.budget.pending_attempts())
        report["budget"] = {"limit_microusd": request.max_cost_microusd,
            "spent_microusd": gateway.policy.budget.spent_microusd, "pending_attempts": pending,
            "cost_status": "PENDING_SETTLEMENT" if pending else "SETTLED",
            "spent_interpretation": "Settled billed costs plus unresolved maximum-liability reservations"}
        report["usage"] = {key: sum(row.get("response", {}).get(key, 0) for row in calls.records)
                           for key in ("input_tokens", "output_tokens")}
        if provider == Provider.ANTHROPIC:
            observations = [r.get("liability_evidence", {}).get("usage_cost_observation") for r in calls.records]
            observed = [o for o in observations if o is not None]
            report["cost_observation"] = {"status":"USAGE_PRICED_NOT_INVOICE_SETTLED",
                "observed_calls":len(observed), "unobserved_calls":len(calls.records)-len(observed),
                "cost_microusd":sum(o["cost_microusd"] for o in observed)}
    _summarize(report, cases)
    if report.get("prior_run") is not None:
        report["aggregate_budget"] = {"attempts":report["prior_run"]["attempts"]+report["calls_attempted"],
            "ledger_debit_microusd":report["prior_run"]["retained_reservations_microusd"]+report.get("budget",{}).get("spent_microusd",0),
            "attempt_limit":120, "limit_microusd":25000000}
    report["receipt_digest"] = digest_bytes(canonical_bytes(report))
    _write(directory / "report.json", report)
    return report
