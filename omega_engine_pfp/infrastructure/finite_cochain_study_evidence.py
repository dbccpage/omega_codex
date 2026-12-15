"""Offline replay, independent cycle checks, accounting audit and evidence ZIP.

This is the only study path that opens private truth after freezing. It never
constructs a provider or resolves a key. AuthorityEffect: None.
"""

from decimal import Decimal, ROUND_CEILING
import json
from pathlib import Path
import sqlite3
import zipfile

from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_pfp.infrastructure.adapters.finite_cochain_study import FiniteCochainStudyPort
from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical, digest
from omega_engine_pfp.infrastructure.estimated_gateway import anthropic_price, rate_anthropic_usage
from omega_engine_pfp.infrastructure.finite_cochain_protocol import valid_residuals
from omega_engine_pfp.infrastructure.finite_cochain_study_config import study as study_config
from omega_engine_pfp.infrastructure.finite_cochain_study_run import ARMS, POLICIES, save_pair, verify_freeze
from omega_engine_pfp.infrastructure.finite_cochain_study_tasks import independent_answer_check, validate_oracle_case
from omega_engine_applications.prompt_workbench_bench.score import exact_mcnemar
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1
from omega_engine_woland.use_cases.providers.completion import request_digest


def ledger_state(path):
    with sqlite3.connect(Path(path).resolve().as_uri()+"?mode=ro", uri=True) as connection:
        rows = connection.execute("SELECT state FROM provider_budget").fetchall()
    if len(rows) != 1:
        raise ValueError("LEDGER_CARDINALITY")
    return json.loads(rows[0][0])


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def audit(root, mirror, phase="main"):
    root, mirror = Path(root), Path(mirror)
    manifest, frozen_sha = verify_freeze(root, mirror)
    config = study_config(manifest.get("study_version"))
    max_tokens = config["max_output_tokens"]
    budget=manifest["budget"]
    allocated=sum(budget["pilot_scope_limits_microusd"])+sum(budget.get("main_scope_limits_microusd",[]))
    require(allocated+budget.get("prior_thread_reserve_microusd",0)+budget.get("superseded_pilot_reserve_microusd",0)<=budget.get("total_cap_microusd",5000000),"TOTAL_BUDGET_ALLOCATION")
    pilot = phase in ("pilot-0", "pilot-1")
    require(pilot or phase == "main", "PHASE")
    phase_arms = tuple(config["pilot_arms"]) if pilot else ARMS
    cases = [json.loads(line) for line in (root/("pilot_private.jsonl" if pilot else "private_oracle.jsonl")).read_text().splitlines()]
    for case in cases: validate_oracle_case(case)
    truth = {c["public_task"]["task_id"]:c for c in cases}
    phase_root, phase_mirror = root/phase, mirror/phase
    phase_summary = json.loads((phase_root/"phase_summary.json").read_bytes())
    require(phase_summary["status"] == "COMPLETED", "INCOMPLETE_PHASE")
    price = anthropic_price(json.loads((root/"pricing.json").read_bytes()), manifest["model"])
    host = RustSymbolGameHost(root/"bin/omega_symbol_game.exe")
    claims, generations, spent = {}, set(), 0
    scope_count = 0
    for path in sorted(phase_root.glob("accounting-*.sqlite3")):
        state = ledger_state(path)
        require(state == ledger_state(phase_mirror/path.name), "LEDGER_MIRROR_DRIFT")
        index = int(path.stem.split("-")[-1])
        limit = manifest["budget"]["pilot_scope_limits_microusd"][int(phase[-1])] if pilot else manifest["budget"]["main_scope_limits_microusd"][index]
        require(state["limit"] == limit, "SCOPE_LIMIT")
        require(state["run_scope"]["objective_sha256"] == frozen_sha
            and state["run_scope"]["provider"] == "anthropic"
            and state["run_scope"]["max_calls"] == 60
            and state["run_scope"]["run_id"] == f"{manifest['study_id']}:{frozen_sha}:{phase}:{index}", "SCOPE_IDENTITY")
        require(len(state["attempts"]) <= 60, "SCOPE_CALL_BOUND")
        require(all(a["state"] == "settled" for a in state["attempts"].values()), "UNRECONCILED_ACTION")
        require(sum(a["charged"] for a in state["attempts"].values()) == state["spent"], "SPENT_MISMATCH")
        require(state["spent"] <= limit, "SCOPE_OVERSPEND")
        spent += state["spent"]; scope_count += 1
        for action, claim in state["action_claims"].items():
            require(action not in claims, "DUPLICATE_ACTION")
            claims[action] = (claim, path)
    rows, used_actions = [], set()
    # Replay the policies from raw provider bytes, not stored verdicts.
    for case in cases:
        task = case["public_task"]
        for arm in phase_arms:
            port = FiniteCochainStudyPort(task=task, arm=arm, root=phase_root, mirror=phase_mirror,
                gateway=None, host=host, model=manifest["model"], verify_sources=lambda:None,
                replay=True, price=price, study=config)
            POLICIES[arm]().execute(port)
            receipts = port.results
            first_correct, before_challenge = False, False
            malformed, gate_counts, tokens = 0, {}, dict(input_tokens=0, output_tokens=0)
            false_accepts = 0
            placeholders, dimension_errors, unchanged_repairs, previous_answer = 0, 0, 0, None
            for number, receipt in enumerate(receipts, 1):
                stage = port._path(f"stage_{number}")
                raw = (stage/"provider_response.json").read_bytes()
                wire = json.loads(raw)
                request = json.loads((stage/"request.json").read_bytes())
                reservation = json.loads((stage/"reservation.json").read_bytes())
                action = reservation["action"]
                require(action in claims and action not in used_actions, "ACTION_BINDING")
                used_actions.add(action)
                claim, ledger = claims[action]
                require(claim == json.loads((stage/"canonical_action.json").read_bytes()), "CLAIM_DRIFT")
                require(claim["state"] == "settled" and claim["actual"] is None, "RATED_STATE")
                require(claim["binding"]["model"] == manifest["model"] and claim["binding"]["provider"] == "anthropic", "PROVIDER_DRIFT")
                reconstructed=CandidateRequest(request["system"],request["messages"][0]["content"],
                    decoding=DecodingParamsV1(allow_fallbacks=False,require_parameters=True,
                        thinking=config["thinking"],effort=config["effort"],
                        response_format=dict(type="json_schema",json_schema=dict(name="finite_cochain_turn",strict=True,
                            schema=request["output_config"]["format"]["schema"]))))
                require(claim["binding"]["action_id"]==action and claim["binding"]["request_digest"]==request_digest(reconstructed),"REQUEST_DIGEST_BINDING")
                require(claim["max_output_tokens"] == max_tokens and request["max_tokens"] == max_tokens, "OUTPUT_BOUND")
                require(request["model"] == manifest["model"] and request.get("thinking") == {"type":config["thinking"]}, "DECODING_DRIFT")
                require(request.get("output_config", {}).get("effort") == config["effort"], "EFFORT_DRIFT")
                require(not any(k in request for k in ("temperature", "top_p", "top_k", "tools")), "DECODING_OR_TOOL_DRIFT")
                rated = int((Decimal(rate_anthropic_usage(wire, price))*1000000).to_integral_value(rounding=ROUND_CEILING))
                require(claim["charged"] == claim["rated_microusd"] == receipt["cost_microusd"] == rated, "RATING_MISMATCH")
                require(claim["wire_sha256"] == digest(raw) and claim["wire_bytes"] == len(raw), "WIRE_BINDING")
                require((ledger.parent/(ledger.name+".replies")/claim["wire_file"]).read_bytes() == raw, "CANONICAL_WIRE_DRIFT")
                require(wire["id"] == claim["generation_id"] and wire["id"] not in generations, "GENERATION_REUSE")
                generations.add(wire["id"])
                # Independent quote arithmetic, without another admission mechanism.
                payload_bytes = len(request["system"].encode()) + len(request["messages"][0]["content"].encode())
                estimated = payload_bytes+256
                quote = 2*int(((Decimal("0.0000001")*estimated+Decimal("0.0000005")*max_tokens)*1000000).to_integral_value(rounding=ROUND_CEILING))
                require(claim["input_token_estimate"] == estimated and claim["reserved"] == reservation["quoted_microusd"] == quote, "QUOTE_MISMATCH")
                for key in tokens: tokens[key] += wire["usage"][key]
                result = receipt["result"]
                malformed += not result["schema_valid"]
                for gate in result.get("gate_failures", []): gate_counts[gate] = gate_counts.get(gate,0)+1
                if receipt["stage_id"] == "P4_CHALLENGE":
                    probe = result.get("challenge")
                    if probe:
                        # Extract exactly the model's packet; policy replay already validates its binding/schema.
                        text = "".join(c["text"] for c in wire["content"] if c["type"] == "text").strip()
                        packet = json.loads(text)["answer"]
                        for key in ("control", "attack"):
                            shadow = independent_answer_check(case, packet[key])
                            require(shadow == probe[key+"_report"]["accepted"], "CHECKER_SHADOW_DISAGREEMENT")
                    continue
                answer = result.get("answer")
                shadow = independent_answer_check(case, answer)
                if config["feedback"] == "residuals":
                    tokens = result.get("host_residuals")
                    require(valid_residuals(tokens), "RESIDUAL_GRAMMAR_OR_MISSING")
                    require(not (shadow and tokens), "RESIDUALS_ON_INDEPENDENTLY_CORRECT_CANDIDATE")
                    dimension_errors += any(":LENGTH" in token for token in tokens)
                if isinstance(answer, dict):
                    certificates = answer.get("certificates") if isinstance(answer.get("certificates"), list) else []
                    placeholders += bool(certificates) and all(isinstance(c, dict)
                        and all(v == "0" for k in ("potential", "dual_witness") for v in (c.get(k) or ["x"]))
                        for c in certificates)
                    comparable = {k: v for k, v in answer.items() if k != "action"}
                    unchanged_repairs += number > 1 and comparable == previous_answer
                    previous_answer = comparable
                native = result.get("mathematical_check", {}).get("accepted", False)
                if "mathematical_check" in result:
                    require(shadow == native, "CHECKER_SHADOW_DISAGREEMENT")
                accepted = result["status"] in ("HOST_ACCEPTED", "TYPED_REFUSAL")
                false_accepts += accepted and not shadow
                before_challenge |= accepted and shadow
                if number == 1: first_correct = accepted and shadow
            summary = port.summary
            correct = independent_answer_check(case, summary["final_proposal"])
            under = case["private_oracle"]["underdetermined"]
            rows.append(dict(task_id=task["task_id"], arm=arm, underdetermined=under,
                final_correct=correct and summary["status"] == ("TYPED_REFUSAL" if under else "HOST_ACCEPTED"),
                first_correct=first_correct, before_challenge=before_challenge,
                over_refusal=not under and isinstance(summary["final_proposal"],dict) and summary["final_proposal"].get("status")=="UNKNOWN",
                accepted_over_refusal=not under and summary["status"]=="TYPED_REFUSAL",
                false_accepts=false_accepts, malformed=malformed, gates=gate_counts,
                **({} if config["version"] == "v8" else dict(placeholder_replies=placeholders,
                    dimension_error_replies=dimension_errors, unchanged_followups=unchanged_repairs)),
                calls=len(receipts), cost_microusd=summary["cost_microusd"], tokens=tokens,
                status=summary["status"], failure_class=summary["failure_class"]))
    require(used_actions == set(claims), "UNMATCHED_PROVIDER_ACTIONS")
    require(sum(r["cost_microusd"] for r in rows) == spent == phase_summary["rated_microusd"], "PHASE_COST_MISMATCH")
    require(scope_count == (1 if pilot else len(manifest["budget"]["main_scope_limits_microusd"])), "SCOPE_COUNT")
    for path in phase_root.rglob("*"):
        if path.is_file() and path.suffix not in (".sqlite3", "-wal", "-shm") and not path.name.endswith(("-wal", "-shm")):
            require(path.read_bytes() == (phase_mirror/path.relative_to(phase_root)).read_bytes(), "ARTIFACT_MIRROR_DRIFT")
    by_arm={}
    for arm in phase_arms:
        selected=[r for r in rows if r["arm"]==arm]
        keys=("first_correct","before_challenge","over_refusal","accepted_over_refusal","false_accepts","malformed","calls","cost_microusd")
        if config["version"] != "v8":
            keys += ("placeholder_replies","dimension_error_replies","unchanged_followups")
        by_arm[arm]={key:sum(r[key] for r in selected) for key in keys}
        by_arm[arm].update(determined_correct=sum(r["final_correct"] and not r["underdetermined"] for r in selected),
            refusals_correct=sum(r["final_correct"] and r["underdetermined"] for r in selected),
            tokens={key:sum(r["tokens"][key] for r in selected) for key in ("input_tokens","output_tokens")})
    if pilot and config["version"] != "v8":
        return calibration_report(root, mirror, phase, phase_root, frozen_sha, manifest, config, cases, rows, by_arm, spent)
    rule = config["win_rule"]
    a,b=by_arm["A"],by_arm["B"]
    win=(b["determined_correct"]-a["determined_correct"]>=rule["primary_gain_tasks"] and b["false_accepts"]<=a["false_accepts"]) or (
        b["determined_correct"]==a["determined_correct"] and b["refusals_correct"]-a["refusals_correct"]>=rule["alternative_refusal_gain_tasks"]
        and b["over_refusal"]-a["over_refusal"]<=rule["alternative_over_refusal_increase_at_most"] and b["false_accepts"]<=a["false_accepts"])
    floor = config["floor_determined_at_most"]
    at_floor = floor is not None and all(by_arm[arm]["determined_correct"] <= floor for arm in ARMS)
    comparisons={}
    for other in ("A","Bminus"):
        paired={r["task_id"]:r for r in rows if r["arm"]==other and not r["underdetermined"]}
        b_only=sum(r["final_correct"] and not paired[r["task_id"]]["final_correct"] for r in rows if r["arm"]=="B" and not r["underdetermined"])
        other_only=sum(not r["final_correct"] and paired[r["task_id"]]["final_correct"] for r in rows if r["arm"]=="B" and not r["underdetermined"])
        comparisons["B_vs_"+other]=dict(b_only=b_only,other_only=other_only,exact_mcnemar_p=exact_mcnemar(b_only,other_only))
    report=dict(status="AUDITED",phase=phase,manifest_sha256=frozen_sha,
        tasks=len(cases),sessions=len(rows),rated_microusd=spent,arms=by_arm,comparisons=comparisons,
        decision="PILOT_MECHANICAL_ADMISSION_ONLY" if pilot else ("FLOOR_NO_COMPARISON" if at_floor else
            "WIN_ON_PREREGISTERED_RULE" if win else "NO_WIN_ON_PREREGISTERED_RULE"),
        checker_disagreements=0, rows=rows, authority_effect="None")
    save_pair(root, mirror, phase+"/audit.json", report)
    if pilot:
        save_pair(root, mirror, phase+"/admission.json",dict(manifest_sha256=frozen_sha,
            audit_sha256=digest(canonical(report)),phase_summary_sha256=digest((phase_root/"phase_summary.json").read_bytes()),
            admission="MECHANICAL_REPLAY_ACCOUNTING_AND_SHADOW_PASSED",accuracy_threshold=None))
    return report


def calibration_outcome(bound_sessions, accepted, spent, calls, projection, config):
    """Ordered gates: mechanics, floor, then projected main cost (integers only)."""
    # (spent/calls) * (fixed + calls/k) * tasks <= ceiling, multiplied by calls*k.
    k = projection["calibration_tasks"]
    numerator = spent * (projection["fixed_calls_per_task"] * k + calls) * projection["main_tasks"]
    denominator = calls * k
    within = calls > 0 and numerator <= projection["ceiling_microusd"] * denominator
    if bound_sessions < config["calibration_min_bound_replies"]:
        return "NOT_ADMITTED_MECHANICS", numerator, denominator
    if accepted < config["calibration_min_accepted"]:
        return "FLOOR_PERSISTS", numerator, denominator
    if not within:
        return "BUDGET_PROJECTION_EXCEEDED", numerator, denominator
    return "CALIBRATION_PASSED_MECHANICS_FLOOR_AND_PROJECTION", numerator, denominator


def calibration_report(root, mirror, phase, phase_root, frozen_sha, manifest, config, cases, rows, by_arm, spent):
    """v9 calibration: mechanics, then the floor gate, then the cost projection.

    The outcome only decides whether main may start. It tunes nothing: tasks,
    scorer, prompts and decoding stay as frozen. Integer arithmetic only.
    """
    bound_sessions = 0
    for row in rows:
        stage_root = phase_root/"turns"/f"{row['task_id']}-{row['arm']}"
        bound_sessions += any(json.loads(p.read_bytes())["result"].get("schema_valid") is True
                              for p in stage_root.glob("stage_*/receipt.json"))
    accepted = sum(row["before_challenge"] for row in rows)
    calls = sum(row["calls"] for row in rows)
    outcome, numerator, denominator = calibration_outcome(bound_sessions, accepted, spent, calls,
        manifest["calibration"]["projection"], config)
    report = dict(status="AUDITED", phase=phase, manifest_sha256=frozen_sha, tasks=len(cases), sessions=len(rows),
        rated_microusd=spent, arms=by_arm, calibration=dict(sessions_with_bound_reply=bound_sessions,
            independently_correct_acceptances=accepted, calls=calls,
            projected_main_microusd_numerator=numerator,
            projected_main_microusd_denominator=denominator, outcome=outcome),
        decision=outcome, checker_disagreements=0, rows=rows, authority_effect="None")
    save_pair(root, mirror, phase+"/audit.json", report)
    save_pair(root, mirror, phase+"/admission.json", dict(manifest_sha256=frozen_sha,
        audit_sha256=digest(canonical(report)), phase_summary_sha256=digest((phase_root/"phase_summary.json").read_bytes()),
        admission=outcome, accuracy_threshold=config["calibration_min_accepted"]))
    return report


def export(root, destination):
    """Archive only the explicit study root; verify every byte after writing."""
    root, destination=Path(root).resolve(),Path(destination).resolve()
    require(not destination.is_relative_to(root) and not destination.exists(), "EXPORT_DESTINATION")
    files={p.relative_to(root).as_posix():p for p in root.rglob("*") if p.is_file() and not p.name.endswith(("-wal","-shm"))}
    require(not any(p.is_symlink() or p.name == ".env" for p in files.values()), "UNSAFE_EXPORT")
    inventory={name:digest(path.read_bytes()) for name,path in files.items()}
    with zipfile.ZipFile(destination,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as archive:
        for name,path in sorted(files.items()): archive.write(path,name)
        archive.writestr("export_inventory.json",canonical(inventory))
    with zipfile.ZipFile(destination) as archive:
        require(archive.testzip() is None and set(archive.namelist())==set(inventory)|{"export_inventory.json"},"EXPORT_MEMBERS")
        for name,sha in inventory.items(): require(digest(archive.read(name))==sha,"EXPORT_HASH")
    return dict(path=str(destination),sha256=digest(destination.read_bytes()),members=len(inventory))
