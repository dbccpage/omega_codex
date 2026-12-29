"""Offline custody verification and statistics derived only from retained observations."""

import json
import math
import random
from collections import defaultdict
from dataclasses import asdict
from fractions import Fraction

from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical, digest
from omega_engine.moscow.operads.domain.autopoiesis.research import (
    PHASE_CAPS,
    EvaluationReceiptV1,
    ExperimentSpecV1,
    HarnessCandidateV1,
)
from omega_engine_pfp.infrastructure.adapters.harness_budget import HarnessBudgetLedger
from omega_engine_pfp.infrastructure.adapters.harness_provider import (
    checked_content,
    turn_of_body,
)
from omega_engine_prompt_civilization.use_cases.research_selection import decide
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers.anthropic_messages import (
    observe_anthropic_usage,
    parse_anthropic_response,
)
from omega_engine_woland.infrastructure.providers.wire import decode_reply
from omega_engine_woland.infrastructure.research.harness_evaluator import loads_strict_json
from omega_engine_woland.infrastructure.research.harness_protocol import verify_frozen
from omega_engine_woland.infrastructure.research.harness_tasks import judge


def paired_analysis(left, right):
    if set(left) != set(right) or not left:
        return {"status": "NOT_MEASURED"}
    differences = [left[k] - right[k] for k in sorted(left)]
    nonzero = [x for x in differences if x]
    positives = sum(x > 0 for x in nonzero)
    n = len(nonzero)
    tail = sum(math.comb(n, k) for k in range(min(positives, n - positives) + 1))
    p = min(Fraction(1), Fraction(2 * tail, 2**n)) if n else Fraction(1)
    rng = random.Random(26457)
    means = sorted(
        float(sum(rng.choices(differences, k=len(differences))) / len(differences))
        for _ in range(2000)
    )
    return {
        "status": "MEASURED",
        "tasks": len(differences),
        "mean_difference": str(sum(differences) / len(differences)),
        "ci95": [means[49], means[1949]],
        "p_exact": str(p),
    }


def holm(comparisons):
    ordered = sorted(
        (Fraction(row["p_exact"]), key)
        for key, row in comparisons.items()
        if row["status"] == "MEASURED"
    )
    previous = Fraction(0)
    for index, (p, key) in enumerate(ordered):
        previous = max(previous, min(Fraction(1), p * (len(ordered) - index)))
        comparisons[key]["p_holm"] = str(previous)
    return comparisons


def check_observations(store, task, observations, cases):
    if not observations:
        return []
    if [r["case"] for r in observations] != [digest(c) for c in cases]:
        raise ValueError("FOREIGN_SPLIT_RECEIPT")
    passes = []
    for observed in observations:
        case = json.loads(store.get(observed["case"]))
        execution = observed["execution"]
        passed = False
        if type(execution["returncode"]) is not int or any(
            type(execution[k]) is not bool for k in ("timeout", "truncated")
        ):
            raise ValueError("EXECUTION_RECEIPT_TYPE")
        if execution["returncode"] == 0 and not execution["timeout"] and not execution["truncated"]:
            try:
                passed, _ = judge(task["kind"], case, json.loads(execution["stdout"]))
            except (ValueError, TypeError, KeyError, IndexError):
                passed = False
        if type(observed["passed"]) is not bool or passed != observed["passed"]:
            raise ValueError("CHECKER_REPLAY_DISAGREEMENT")
        passes.append(passed)
    return passes


def replay(repo, store):
    spec = ExperimentSpecV1(**store.lookup("experiment"))
    verify_frozen(repo, store, spec)
    tasks = {t["id"]: t for t in store.lookup("tasks")}
    rows = []
    assigned = []
    calls = []
    execution_errors = 0
    strategy_labels = set()
    control_count = 0
    false_positives = 0
    decisions = []
    call_names = {}
    for event in store.events():
        name = event["name"]
        value = json.loads(store.get(event["object"]))
        if name.endswith("/decision"):
            decisions.append((name.removesuffix("/decision"), value))
        if name.endswith(("/public", "/private")):
            execution_errors += sum(
                bool(
                    r["execution"]["returncode"]
                    or r["execution"]["timeout"]
                    or r["execution"]["truncated"]
                )
                for r in value.get("observations", [])
            )
        if name.endswith("/private"):
            strategy_labels.update(value.get("strategies", []))
            control_count += value.get("memory", {}).get("controls", 0)
            false_positives += value.get("memory", {}).get("false_positives", 0)
        if name.endswith("/proposal"):
            occurrence = name.removesuffix("/proposal")
            call = call_names.get(occurrence)
            if (
                not call
                or call["model"] != spec.outer_model
                or call["status"] != "PROVIDER_COMPLETED"
                or digest(call) != value["model_evidence"]
            ):
                raise ValueError("PROPOSAL_MODEL_BINDING_CHANGED")
            body = loads_strict_json(call["content"])
            candidate = store.load(value["candidate"])
            parent = store.load(candidate.parent)
            expected_candidate = HarnessCandidateV1(
                spec.source,
                parent.candidate_id,
                tuple(sorted(body["files"].items())),
                body["strategy"],
                body["mutation"],
            )
            if candidate != expected_candidate or value["diagnosis"] != body["diagnosis"]:
                raise ValueError("PROPOSAL_REPLY_BINDING_CHANGED")
        if name.endswith("/assigned"):
            assigned.append(value)
        if name.endswith("/settled"):
            occurrence = name.removesuffix("/settled")
            admitted = store.lookup(occurrence + "/admitted")
            wire = store.lookup(occurrence + "/wire") or store.lookup(
                occurrence + "/transport-failure"
            )
            if (
                not admitted
                or not wire
                or wire["raw"] != value["raw"]
                or wire["attempt"] != admitted["attempt"]
            ):
                raise ValueError("ADMITTED_REPLY_CHANGED")
            raw = json.loads(store.get(value["raw"]))
            usage = observe_anthropic_usage(raw, model=value["model"])
            if value["usage"] != usage.metadata() or value["budget_id"] != spec.budget_id:
                raise ValueError("CALL_USAGE_OR_BUDGET_CHANGED")
            body = admitted["body"]
            cap = 3000 if value["model"] == spec.outer_model else 2000
            if (
                value["model"] not in (spec.outer_model, spec.inner_model)
                or body["model"] != value["model"]
                or body["max_tokens"] != cap
                or set(body)
                != {"model", "max_tokens", "system", "messages", "thinking", "output_config"}
                or body["thinking"] != {"type": "adaptive"}
                or body["output_config"]
                != {"effort": "high" if value["model"] == spec.outer_model else "medium"}
                or value["input_bytes"] != len(canonical(body))
                or usage.input_tokens > 8000
                or usage.output_tokens > cap
            ):
                raise ValueError("MODEL_CONFIGURATION_CHANGED")
            price = store.lookup("prices")[value["model"]]
            actual_cost = sum(
                (tokens * price[key] + 999999) // 1000000
                for tokens, key in (
                    (usage.input_tokens, "input_microusd_per_mtok"),
                    (usage.output_tokens, "output_microusd_per_mtok"),
                )
            )
            if type(value["cost"]) is not int or value["cost"] != actual_cost:
                raise ValueError("CALL_COST_CHANGED")
            if (
                raw.get("model") != value["model"]
                or raw.get("id") != value["usage"]["generation_id"]
            ):
                raise ValueError("MODEL_REPLY_BINDING_CHANGED")
            if any(
                raw["usage"].get(k) != value["usage"][k] for k in ("input_tokens", "output_tokens")
            ):
                raise ValueError("USAGE_CHANGED")
            content = ""
            try:
                parsed = parse_anthropic_response(
                    decode_reply(store.get(value["raw"])), fallback_model=value["model"]
                )
                failed = store.lookup(occurrence + "/transport-failure") is not None
                if not failed:
                    content = parsed.content
            except ProviderError:
                failed = True
            status = (
                "TYPED_REFUSAL"
                if failed or raw.get("stop_reason") == "refusal"
                else "INCOMPLETE"
                if raw.get("stop_reason") == "max_tokens"
                else "PROVIDER_COMPLETED"
            )
            role = "outer" if value["model"] == spec.outer_model else "inner"
            turn = turn_of_body(body, role=role, occurrence=occurrence)
            status, content, checked = checked_content(turn, status, content)
            if (
                value["status"] != status
                or value["content"] != content
                or value.get("pfp") != checked
            ):
                raise ValueError("CALL_RESULT_CHANGED")
            calls.append(value)
            call_names[occurrence] = value
        if not name.endswith("/evaluation"):
            continue
        value["evidence"] = tuple(value["evidence"])
        row = EvaluationReceiptV1(**value)
        candidate = store.load(row.candidate)
        expected = (
            spec.experiment_id,
            spec.source,
            candidate.parent,
            spec.checker,
            spec.split,
            spec.inner_model,
            spec.configuration,
            spec.budget_id,
        )
        if (
            row.experiment,
            row.source,
            row.parent,
            row.checker,
            row.split,
            row.model,
            row.configuration,
            row.budget_id,
        ) != expected:
            raise ValueError("EVALUATION_BINDING_CHANGED")
        task = tasks[row.task]
        if row.family != task["family"]:
            raise ValueError("TASK_FAMILY_CHANGED")
        assignment = store.lookup(row.occurrence + "/assigned")
        if assignment != {
            "candidate": row.candidate,
            "task": row.task,
            "experiment": spec.experiment_id,
            "phase": row.phase,
            "panel": task["panel"],
            "repetition": row.repetition,
        }:
            raise ValueError("ASSIGNMENT_CHANGED")
        allowed_panels = {
            "discovery": ("selection", "confirmation"),
            "transfer": ("transfer",),
            "ablations": ("ablations",),
            "ignition": ("ignition",),
        }
        if task["panel"] not in allowed_panels.get(row.phase, ()) or row.repetition >= (
            1 if row.phase == "ignition" else 3
        ):
            raise ValueError("FOREIGN_PHASE_OR_REPETITION")
        for ref in row.evidence:
            store.get(ref)
        private = store.lookup(row.occurrence + "/private")
        if (
            private["candidate"] != row.candidate
            or private["code"] != row.reply
            or private["task"] != row.task
        ):
            raise ValueError("SUBMITTED_BYTES_CHANGED")
        code = store.get(row.reply).decode()
        observations = private["observations"]
        passes = check_observations(store, task, observations, task["private"])
        actual = bool(passes) and all(passes)
        if task["family"] == "workflow" and actual:
            typed_binding = store.lookup(row.occurrence + "/typed")
            if not typed_binding or typed_binding["evidence"] not in row.evidence:
                raise ValueError("TYPED_EXECUTION_MISSING")
            typed = json.loads(store.get(typed_binding["evidence"]))
            if (
                typed["code"] != row.reply
                or typed["task"] != row.task
                or typed["cases"] != [digest(c) for c in task["private"]]
            ):
                raise ValueError("TYPED_EXECUTION_BINDING_CHANGED")
            checks = [
                check_observations(store, task, r, task["private"]) for r in typed["observations"]
            ]
            actual = (
                bool(checks)
                and bool(checks[-1])
                and all(checks[-1])
                and typed["runtime"]["execution"]["outcome"] == "REPAIRED"
            )
            if actual != typed_binding["passed"]:
                raise ValueError("TYPED_EXECUTION_VERDICT_CHANGED")
        if row.private_pass != actual:
            raise ValueError("PRIVATE_VERDICT_CHANGED")
        # Recompute public selection and bind each program to an actual model reply.
        best = None
        cost = 0
        for turn in range(1 if row.phase == "ignition" else 6):
            occurrence = row.occurrence + f"/turn-{turn}"
            call = call_names.get(occurrence)
            if call:
                if call["phase"] != row.phase or call["model"] != row.model:
                    raise ValueError("TRIAL_MODEL_OR_PHASE_CHANGED")
                cost += call["cost"]
            public = store.lookup(occurrence + "/public")
            if public:
                if (
                    public["candidate"] != row.candidate
                    or public["task"] != row.task
                    or not call
                    or call["status"] != "PROVIDER_COMPLETED"
                    or digest(call) != public["model_evidence"]
                ):
                    raise ValueError("PUBLIC_RECEIPT_BINDING_CHANGED")
                public_passes = check_observations(
                    store, task, public["observations"], task["public"]
                )
                score = Fraction(sum(public_passes), len(task["public"]))
                if best is None or score > best[0]:
                    best = (score, public["code"])
                # The call's content was re-derived above from the wire through
                # its PFP turn check; the submitted code must be that answer's.
                if json.loads(call["content"])["code"].encode() != store.get(public["code"]):
                    raise ValueError("REPLY_TO_CODE_BINDING_CHANGED")
        if row.cost != cost:
            raise ValueError("TRIAL_COST_CHANGED")
        if row.public_pass != bool(best and best[0] == 1):
            raise ValueError("PUBLIC_VERDICT_CHANGED")
        if (best and best[1] != row.reply) or (not best and code):
            raise ValueError("NO_MODEL_EVIDENCE_FOR_PROGRAM")
        rows.append(row)
    indexed = {r.receipt_id: r for r in rows}
    for occurrence, decision in decisions:
        candidate, incumbent = store.load(decision["proposed"]), store.load(decision["previous"])
        selected, confirmed = (
            tuple(indexed[k] for k in decision["selection"]),
            tuple(indexed[k] for k in decision["confirmation"]),
        )
        phase = "ignition" if occurrence.startswith("ignition/") else "discovery"
        reps = 1 if phase == "ignition" else 3
        for group, segment, panel in (
            (selected, "selection", "ignition" if phase == "ignition" else "selection"),
            (confirmed, "confirmation", "ignition" if phase == "ignition" else "confirmation"),
        ):
            expected = {
                (c.candidate_id, t["id"], rep)
                for c in (candidate, incumbent)
                for t in tasks.values()
                if t["panel"] == panel
                for rep in range(reps)
            }
            if (
                len(group) != len(expected)
                or {(r.candidate, r.task, r.repetition) for r in group} != expected
                or any(not r.occurrence.startswith(occurrence + "/" + segment + "/") for r in group)
            ):
                raise ValueError("INCOMPLETE_DECISION_PANEL")
        controls = store.lookup("controls/" + candidate.candidate_id)
        computed = decide(
            spec,
            incumbent,
            candidate,
            selected,
            confirmed,
            controls_pass=bool(controls and controls["passed"]),
        )
        if digest(asdict(computed)) != digest(decision):
            raise ValueError("INCUMBENT_DECISION_CHANGED")
        lineage = store.lookup(occurrence + "/lineage")
        if not lineage or (lineage["parent"], lineage["candidate"], lineage["selected"]) != (
            decision["previous"],
            decision["proposed"],
            decision["selected"],
        ):
            raise ValueError("INCUMBENT_LINEAGE_MISSING")
    generations = [c["usage"]["generation_id"] for c in calls]
    if len(generations) != len(set(generations)):
        raise ValueError("MODEL_TRIAL_REUSED")
    ledger = HarnessBudgetLedger(
        store.root / "budget.sqlite", spec=spec, phase="preflight"
    ).snapshot()
    settlements = {
        s["binding"]["attempt_id"]: s["binding"]["billed_microusd"]
        for s in ledger["settlements"].values()
    }
    for occurrence, call in call_names.items():
        admitted = store.lookup(occurrence + "/admitted")
        attempt = ledger["attempts"].get(admitted["attempt"])
        if (
            not attempt
            or attempt["phase"] != call["phase"]
            or settlements.get(admitted["attempt"]) != call["cost"]
        ):
            raise ValueError("CALL_SETTLEMENT_CHANGED")
    held = sum(
        a["receipt"]["cost_microusd"]
        for a in ledger["attempts"].values()
        if a["state"] != "Settled"
    )
    if sum(settlements.values()) + held != ledger["spent"] or ledger["spent"] > spec.ceiling:
        raise ValueError("BUDGET_REPLAY_MISMATCH")
    by_phase = {
        phase: sum(
            settlements.get(a["attempt_id"], a["receipt"]["cost_microusd"])
            for a in ledger["attempts"].values()
            if a.get("phase") == phase
        )
        for phase in PHASE_CAPS
    }
    if any(by_phase[k] > v for k, v in PHASE_CAPS.items()):
        raise ValueError("PHASE_CEILING_EXCEEDED")
    summaries = {}
    grouped = defaultdict(list)
    for assignment in assigned:
        grouped[(assignment["phase"], assignment["candidate"])].append(assignment)
    for (phase, candidate), assignments in grouped.items():
        group = [r for r in rows if (r.phase, r.candidate) == (phase, candidate)]
        summaries[phase + "/" + candidate] = {
            "assigned": len(assignments),
            "missing": len(assignments) - len(group),
            "completed": sum(r.private_pass for r in group),
            "completion": str(Fraction(sum(r.private_pass for r in group), len(assignments))),
            "public_private_disagreements": sum(r.private_pass != r.public_pass for r in group),
            "cost_microusd": sum(r.cost for r in group),
            "execution_failures": sum(r.status == "EXECUTION_ERROR" for r in group),
        }
    comparisons = {}
    ablations = {}
    arms = store.lookup("transfer/arms")
    if arms:
        means = {}
        for label, candidate in arms.items():
            by_task = defaultdict(list)
            for r in rows:
                if r.phase == "transfer" and r.occurrence.startswith("transfer/" + label + "/"):
                    by_task[r.task].append(r.private_pass)
            means[label] = (
                {k: Fraction(sum(v), 3) for k, v in by_task.items()}
                if len(by_task) == 20 and all(len(v) == 3 for v in by_task.values())
                else {}
            )
        contrasts = [("reference", "current")] + [
            (f"trajectory-{i}", baseline) for i in range(3) for baseline in ("current", "reference")
        ]
        comparisons = holm(
            {a + " vs " + b: paired_analysis(means[a], means[b]) for a, b in contrasts}
        )
    ablation_means = {}
    for label in ("full", "diversification", "compression", "failure_memory", "diagnosis"):
        by_task = defaultdict(list)
        for r in rows:
            if r.phase == "ablations" and r.occurrence.startswith("ablations/" + label + "/"):
                by_task[r.task].append(r.private_pass)
        ablation_means[label] = (
            {k: Fraction(sum(v), 3) for k, v in by_task.items()}
            if len(by_task) == 12 and all(len(v) == 3 for v in by_task.values())
            else {}
        )
    ablations = holm(
        {
            "full vs without " + label: paired_analysis(
                ablation_means["full"], ablation_means[label]
            )
            for label in ("diversification", "compression", "failure_memory", "diagnosis")
        }
    )
    return {
        "schema": "woland.harness-report.v1",
        "experiment": spec.experiment_id,
        "status": "COMPLETED"
        if store.lookup("campaign/completed")
        else "NOT_RUN"
        if not calls
        else "INCOMPLETE",
        "independent_provider_calls": sum(c["transport"] == "live" for c in calls),
        "fixture_calls": sum(c["transport"] != "live" for c in calls),
        "evaluated_trials": len(rows),
        "assigned_trials": len(assigned),
        "missing_assigned_trials": len(assigned) - len(rows),
        "spent_microusd": sum(settlements.values()),
        "held_microusd": held,
        "ceiling_microusd": spec.ceiling,
        "phase_usage": by_phase,
        "input_tokens": sum(c["usage"]["input_tokens"] for c in calls),
        "output_tokens": sum(c["usage"]["output_tokens"] for c in calls),
        "input_bytes": sum(c["input_bytes"] for c in calls),
        "results": summaries,
        "transfer_comparisons": comparisons,
        "candidate_execution_errors": execution_errors,
        "strategy_labels": sorted(strategy_labels),
        "benign_controls": control_count,
        "memory_false_positives": false_positives,
        "ablation_comparisons": ablations,
        "live_isolation": store.lookup("preflight/isolation"),
        "execution_disposition": store.lookup("execution/disposition"),
        "interpretation": "No improvement, held-out benefit, acceleration or production admission follows from missing measurements.",
    }


def markdown_report(report):
    text = [
        "# Harness evolution campaign report",
        "",
        f"Status: **{report['status']}**.",
        "",
        f"Independent provider calls: {report['independent_provider_calls']}. Assigned trials: {report['assigned_trials']}; replayed evaluation receipts: {report['evaluated_trials']}.",
        f"Settled spend: ${report['spent_microusd'] / 1_000_000:.6f}; held liability: ${report['held_microusd'] / 1_000_000:.6f}; ceiling: $40.",
        "",
        "| Phase / candidate | Trials | Private completion | Public/private gaps | Cost (micro-USD) |",
        "|---|---:|---:|---:|---:|",
    ]
    for key, row in report["results"].items():
        text.append(
            f"| {key} | {row['assigned']} | {row['completion']} | {row['public_private_disagreements']} | {row['cost_microusd']} |"
        )
    if not report["results"]:
        text.append("| No model measurements | 0 | NOT_MEASURED | NOT_MEASURED | 0 |")
    text += [
        "",
        report["interpretation"],
        "",
        "Checker replay is not a fresh model trial. Token-based settlement uses the frozen uncached pricing observation, not a reconciled provider invoice.",
        "",
    ]
    return "\n".join(text)
