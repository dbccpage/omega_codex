"""Public inner search followed by isolated private grading. No private feedback in search."""

import ast
import json

from omega_engine_epistemic_immune_system.use_cases.research_memory import (
    FailureObservationV1,
    failure_guidance,
    memory_metrics,
)
from omega_engine.moscow.operads.domain.anti_skills.json_wire import loads_strict_json
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from omega_engine.moscow.operads.domain.autopoiesis.research import EvaluationReceiptV1, HarnessCandidateV1
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.research.harness_tasks import (
    execute_cases,
    participant_task,
    require_checkers,
)
from omega_engine_woland.infrastructure.research.reference_harness import POLICY_ENTRYPOINT
from omega_engine_woland.infrastructure.research.typed_harness_check import typed_check


def parse_proposal(text, *, diagnosis):
    body = loads_strict_json(text)
    if (
        type(body) is not dict
        or set(body) != {"protocol", "diagnosis", "code"}
        or body["protocol"] != "SPK-001"
    ):
        raise ValueError("SPK001_ENVELOPE_REQUIRED")
    code = body["code"]
    if type(code) is not str or not 40 <= len(code.encode()) <= 16384:
        raise ValueError("SUBSTANTIVE_OUTPUT_REQUIRED")
    if type(body["diagnosis"]) is not str or (diagnosis and len(body["diagnosis"].strip()) < 8):
        raise ValueError("DIAGNOSIS_REQUIRED")
    parsed = ast.parse(code)
    if not any(
        isinstance(n, (ast.Call, ast.FunctionDef, ast.For, ast.If)) for n in ast.walk(parsed)
    ):
        raise ValueError("SUBSTANTIVE_OUTPUT_REQUIRED")
    return body


def validate_projection(projected, state):
    """Check the observable feature switches used by predeclared ablations."""
    packet = loads_strict_json(projected["user"])
    options, history = state["options"], state["attempts"]
    if not options["diversification"] and projected["choice"]["strategy"] != "conservative":
        raise ValueError("DIVERSIFICATION_SWITCH_IGNORED")
    if not options["failure_memory"] and packet.get("failure_memory"):
        raise ValueError("MEMORY_SWITCH_IGNORED")
    if not options["diagnosis"] and packet.get("instruction"):
        raise ValueError("DIAGNOSIS_SWITCH_IGNORED")
    if not options["compression"]:
        recent = packet["recent"]
        if len(recent) != len(history) or any(
            digest(item)
            != digest({k: original[k] for k in ("strategy", "score", "error", "evidence", "code")})
            for item, original in zip(recent, history)
        ):
            raise ValueError("COMPRESSION_SWITCH_IGNORED")
    return packet


class HarnessEvaluator:
    def __init__(self, *, spec, store, provider, runner, tasks, repo, repetitions=3, turns=6):
        self.spec, self.store, self.provider, self.runner, self.tasks, self.repo = (
            spec,
            store,
            provider,
            runner,
            tasks,
            repo,
        )
        self.repetitions, self.turns = repetitions, turns

    def evaluate(self, candidate, *, panel, occurrence, phase):
        rows = []
        for task in self.tasks:
            if task["panel"] != panel:
                continue
            for repetition in range(self.repetitions):
                name = f"{occurrence}/{task['id']}/{repetition}"
                prior = self.store.lookup(name + "/evaluation")
                if prior:
                    prior["evidence"] = tuple(prior["evidence"])
                    row = EvaluationReceiptV1(**prior)
                    if row.candidate != candidate.candidate_id:
                        raise ValueError("ASSIGNMENT_CANDIDATE_CHANGED")
                else:
                    row = self.trial(candidate, task, phase, name, repetition)
                rows.append(row)
        return tuple(rows)

    def trial(self, candidate, task, phase, name, repetition):
        require_checkers((task["kind"],))
        self.store.load(candidate.candidate_id)
        self.store.record(
            name + "/assigned",
            {
                "candidate": candidate.candidate_id,
                "task": task["id"],
                "experiment": self.spec.experiment_id,
                "phase": phase,
                "panel": task["panel"],
                "repetition": repetition,
            },
        )
        files = dict(candidate.files)
        options = json.loads(files["workflow.json"])
        expected = {"diversification", "compression", "failure_memory", "diagnosis"}
        if set(options) != expected or any(type(v) is not bool for v in options.values()):
            raise ValueError("WORKFLOW_OPTIONS_REFUSED")
        attempts = []
        failures = []
        evidence = []
        cost = 0
        best = None
        terminal = "INCOMPLETE"
        fatal = None
        for turn in range(self.turns):
            occurrence = name + f"/turn-{turn}"
            state = {
                "seed": int(digest(occurrence)[:8], 16),
                "root": candidate.candidate_id,
                "attempts": attempts,
                "task": participant_task(task),
                "options": options,
                "memory": failure_guidance(
                    failures, scope=task["kind"], enabled=options["failure_memory"]
                ),
            }
            retained_policy = self.store.lookup(occurrence + "/policy")
            if retained_policy is not None and digest(retained_policy["state"]) != digest(state):
                raise ValueError("RESUMED_CONTEXT_CHANGED")
            policy = (
                retained_policy["execution"]
                if retained_policy
                else self.runner.execute({**files, "entrypoint.py": POLICY_ENTRYPOINT}, state)
            )
            policy_ref = self.store.record(
                occurrence + "/policy", {"state": state, "execution": policy}
            )
            evidence.append(policy_ref)
            if policy["returncode"] or policy["timeout"] or policy["truncated"]:
                terminal = "EXECUTION_ERROR"
                break
            try:
                projected = loads_strict_json(policy["stdout"])
                packet = validate_projection(projected, state)
                required = {candidate.candidate_id, *(a["evidence"] for a in attempts[-2:])}
                if best:
                    required.add(best["evidence"])
                if not required <= set(packet["evidence_refs"]):
                    raise ValueError("REQUIRED_EVIDENCE_REFERENCE_DROPPED")
                if len((projected["system"] + projected["user"]).encode()) > 6100:
                    raise ValueError("CONTEXT_BYTE_BOUND")
                choice = projected["choice"]
                if choice["parent"] not in {
                    candidate.candidate_id,
                    *(a["evidence"] for a in attempts),
                }:
                    raise ValueError("FOREIGN_SEARCH_PARENT")
                call = self.provider.call(
                    projected["system"],
                    projected["user"],
                    role="inner",
                    phase=phase,
                    occurrence=occurrence,
                )
                cost += call.cost
                evidence.append(call.evidence)
                terminal = call.status
                if call.status != "PROVIDER_COMPLETED":
                    raise ValueError("PROVIDER_RESULT_NOT_COMPLETE")
                body = parse_proposal(call.content, diagnosis=options["diagnosis"])
                code = body["code"]
            except ProviderError as exc:
                fatal = exc
                terminal = "INFRASTRUCTURE_ERROR"
                break
            except (ValueError, TypeError, KeyError, SyntaxError):
                # Schema/refusal/truncation consumes an assigned turn; it is not
                # a candidate execution failure and cannot activate error memory.
                attempts.append(
                    {
                        "strategy": "invalid",
                        "score": 0,
                        "error": "OUTPUT_REFUSED",
                        "code": "",
                        "evidence": self.store.record(
                            occurrence + "/refusal", {"status": "TYPED_REFUSAL"}
                        ),
                    }
                )
                continue
            retained_public = self.store.lookup(occurrence + "/public")
            public = (
                retained_public["observations"]
                if retained_public
                else execute_cases(self.runner, code, task, task["public"], self.store)
            )
            ref = self.store.record(
                occurrence + "/public",
                {
                    "candidate": candidate.candidate_id,
                    "task": task["id"],
                    "code": self.store.put(code.encode()),
                    "diagnosis": body["diagnosis"],
                    "observations": public,
                    "model_evidence": call.evidence,
                },
            )
            evidence.append(ref)
            errors = [
                r
                for r in public
                if r["execution"]["returncode"]
                or r["execution"]["timeout"]
                or r["execution"]["truncated"]
            ]
            signature = (
                (errors[0]["execution"]["stdout"].strip().splitlines() or ["EXECUTION_ERROR"])[-1][
                    :256
                ]
                if errors
                else ""
            )
            benign = self.store.lookup(occurrence + "/benign")
            if benign is None:
                benign = self.runner.execute({"entrypoint.py": "print('{}')\n"}, {})
            control = self.store.record(occurrence + "/benign", benign)
            failures.append(
                FailureObservationV1(
                    task["kind"],
                    signature,
                    ref,
                    control,
                    bool(signature and signature in benign["stdout"]),
                    bool(errors),
                )
            )
            attempt = {
                "strategy": choice["strategy"],
                "score": sum(r["passed"] for r in public) / len(public),
                "error": signature,
                "code": code,
                "evidence": ref,
            }
            attempts.append(attempt)
            if best is None or attempt["score"] > best["score"]:
                best = attempt
            if best["score"] == 1:
                break
        code = best["code"] if best else ""
        private = []
        private_pass = False
        if best and fatal is None:
            retained_private = self.store.lookup(name + "/private")
            private = (
                retained_private["observations"]
                if retained_private
                else execute_cases(self.runner, code, task, task["private"], self.store)
            )
            private_pass = all(r["passed"] for r in private)
            if task["family"] == "workflow":
                typed = self.store.lookup(name + "/typed")
                if typed is None:
                    typed_pass, typed_ref = typed_check(
                        self.repo, self.runner, self.store, code, task, task["private"]
                    )
                    self.store.record(
                        name + "/typed", {"passed": typed_pass, "evidence": typed_ref}
                    )
                else:
                    typed_pass, typed_ref = typed["passed"], typed["evidence"]
                evidence.append(typed_ref)
                private_pass = private_pass and typed_pass
            terminal = "HOST_ACCEPTED" if private_pass else "TYPED_REFUSAL"
            if any(
                r["execution"]["returncode"]
                or r["execution"]["timeout"]
                or r["execution"]["truncated"]
                for r in private
            ):
                terminal = "EXECUTION_ERROR"
        elif terminal == "PROVIDER_COMPLETED":
            terminal = "TYPED_REFUSAL"
        private_ref = self.store.record(
            name + "/private",
            {
                "candidate": candidate.candidate_id,
                "task": task["id"],
                "code": self.store.put(code.encode()),
                "observations": private,
                "memory": memory_metrics(failures),
                "strategies": sorted({a["strategy"] for a in attempts}),
                "turns": len(attempts),
            },
        )
        evidence.append(private_ref)
        row = EvaluationReceiptV1(
            self.spec.experiment_id,
            self.spec.source,
            candidate.candidate_id,
            candidate.parent,
            self.spec.checker,
            self.spec.split,
            self.spec.inner_model,
            self.spec.configuration,
            self.spec.budget_id,
            name,
            task["id"],
            task["family"],
            phase,
            repetition,
            self.store.put(code.encode()),
            bool(best and best["score"] == 1),
            private_pass,
            terminal,
            cost,
            tuple(evidence),
        )
        self.store.record(name + "/evaluation", row.to_dict())
        if fatal:
            raise fatal
        return row


class HarnessProposer:
    def __init__(self, provider, store, *, outer=None, runner=None):
        self.provider, self.store, self.outer, self.runner = provider, store, outer, runner

    def propose(self, incumbent, *, occurrence, evidence, phase):
        root = incumbent
        while root.parent != root.source:
            root = self.store.load(root.parent)
        # Keep at most two prior decisions from this trajectory. Other trajectories
        # and transfer results never become outer-loop optimization context.
        trajectory = occurrence.split("/step-", 1)[0] + "/"
        recent = [
            e["object"]
            for e in self.store.events()
            if e["name"].startswith(trajectory) and e["name"].endswith(("/decision", "/rejected"))
        ][-2:]
        by_task = {}
        for row in evidence:
            by_task.setdefault(row.task, []).append(row)
        request = {
            "role": "outer_rewrite",
            "root": root.candidate_id,
            "champion": incumbent.candidate_id,
            "recent_attempts": recent,
            "parent": incumbent.candidate_id,
            "files": dict(incumbent.files),
            "feedback": [
                {
                    "task": task,
                    "private_passes": sum(r.private_pass for r in rows),
                    "public_passes": sum(r.public_pass for r in rows),
                    "assigned": len(rows),
                    "evidence": rows[-1].receipt_id,
                }
                for task, rows in sorted(by_task.items())[:6]
            ],
        }
        system = (
            "Return only JSON with diagnosis, strategy, mutation and files. Files must contain exactly prompt.txt, "
            "workflow.json, search_policy.py and context_policy.py as complete strings. Edit the current harness. "
            "Keep choose(state) and context(state,choice) interfaces, evidence_refs, root/champion/recent evidence "
            "and the four Boolean workflow options. Diagnose the concrete issue before repair. Never edit host "
            "checkers, tasks, splits, transport, budget, credentials or admission. No external dependencies."
        )
        if self.outer is not None:
            # The evolved outer policy selects and compresses the rewrite context;
            # the fixed host rewrite contract and allowed paths remain mandatory.
            files = dict(self.outer.files)
            state = {
                "seed": int(digest(occurrence)[:8], 16),
                "root": incumbent.candidate_id,
                "attempts": [],
                "task": request,
                "options": json.loads(files["workflow.json"]),
                "memory": [],
            }
            policy = self.runner.execute({**files, "entrypoint.py": POLICY_ENTRYPOINT}, state)
            self.store.record(occurrence + "/outer-policy", {"state": state, "execution": policy})
            if policy["returncode"] or policy["timeout"] or policy["truncated"]:
                raise ValueError("OUTER_POLICY_FAILED")
            request = loads_strict_json(policy["stdout"])["user"]
        call = self.provider.call(
            system,
            json.dumps(request, separators=(",", ":")),
            role="outer",
            phase=phase,
            occurrence=occurrence,
        )
        if call.status != "PROVIDER_COMPLETED":
            raise ValueError("REWRITE_PROVIDER_NOT_COMPLETED")
        body = loads_strict_json(call.content)
        if (
            type(body) is not dict
            or set(body) != {"diagnosis", "strategy", "mutation", "files"}
            or type(body["diagnosis"]) is not str
            or len(body["diagnosis"].strip()) < 8
        ):
            raise ValueError("REWRITE_DIAGNOSIS_REQUIRED")
        if type(body["files"]) is not dict:
            raise ValueError("REWRITE_FILES_REQUIRED")
        candidate = HarnessCandidateV1(
            incumbent.source,
            incumbent.candidate_id,
            tuple(sorted(body["files"].items())),
            body["strategy"],
            body["mutation"],
        )
        self.store.retain(candidate)
        self.store.record(
            occurrence + "/proposal",
            {
                "candidate": candidate.candidate_id,
                "model_evidence": call.evidence,
                "diagnosis": body["diagnosis"],
            },
        )
        return candidate
