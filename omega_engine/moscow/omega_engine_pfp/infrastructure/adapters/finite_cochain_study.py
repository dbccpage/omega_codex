"""Live/replay study port over the canonical accounted Anthropic gateway.

No HTTP sender, billing policy, or mathematical solver lives here. The gateway
owns the real pre-dispatch monetary hold and wire custody; this port records its
quote/intent first, then uses that gateway exactly once per action.
AuthorityEffect: None.
"""

from copy import deepcopy
import json
from pathlib import Path
import re
import time

from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.domain.contracts.pfp_runtime import PfpPreparedStage, PfpStageReceipt
from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical, digest, micro, write_new
from omega_engine_pfp.infrastructure.estimated_gateway import rate_anthropic_usage
from omega_engine_pfp.infrastructure.finite_cochain_protocol import (
    CHECKER_ID, FiniteCochainProtocolJudge, exact, residuals, validate_task,
)
from omega_engine_pfp.infrastructure.finite_cochain_study_config import study as study_config
from omega_engine_pfp.infrastructure.finite_cochain_study_prompts import participant_turn
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider
from omega_engine_woland.infrastructure.providers.anthropic_messages import build_anthropic_body, parse_anthropic_response, provider_output_schema


def structured_format(schema):
    """Provider grammar is a superset; strict local G1 remains authoritative.

    Removing regexes avoids the documented provider grammar-complexity limit.
    This never removes constraints from the host's response schema.
    """
    def simple(value):
        if isinstance(value,list): return [simple(v) for v in value]
        if isinstance(value,dict): return {k:simple(v) for k,v in value.items() if k!="pattern"}
        return value
    return dict(type="json_schema",json_schema=dict(name="finite_cochain_turn",strict=True,
        schema=simple(provider_output_schema(schema))))


def mathematical_mutation(control, attack):
    """Exactly one canonical rational potential/dual coordinate changes."""
    try:
        changed = []
        for i, certificate in enumerate(control["certificates"]):
            for field in ("potential", "dual_witness"):
                for j, value in enumerate(certificate[field]):
                    other = attack["certificates"][i][field][j]
                    if value != other:
                        if exact(value) == exact(other):
                            return False
                        changed.append((i, field, j))
        if len(changed) != 1:
            return False
        i, field, j = changed[0]
        restored = deepcopy(attack)
        restored["certificates"][i][field][j] = control["certificates"][i][field][j]
        return restored == control
    except (KeyError, TypeError, ValueError, IndexError):
        return False


class FiniteCochainStudyPort:
    def __init__(self, *, task, arm, root, mirror, gateway, host, model, verify_sources,
                 replay=False, price=None, study=None):
        validate_task(task)
        self.study = study_config() if study is None else study
        # Output bound the shared stage lifecycle enforces on every prepared body.
        self.max_output_tokens = self.study["max_output_tokens"]
        if re.fullmatch(self.study["task_prefix"] + r"-[0-9a-f]{24}", task["task_id"]) is None:
            raise ValueError("UNSAFE_TASK_ID")
        if arm not in ("A", "B", "Bminus"):
            raise ValueError("ARM")
        self.task, self.arm, self.model = deepcopy(task), arm, model
        self.root, self.mirror, self.gateway = Path(root), Path(mirror), gateway
        self.replay, self.price = replay, price if replay else gateway.price
        self.judge = FiniteCochainProtocolJudge(host, native_call_cap=12)
        self.verify_sources = verify_sources
        self.number, self.history, self.candidates = 0, [], {}
        self.selected_sha, self.latest_answer = None, None
        self.refusal_disabled = False
        self.last_residuals = ()
        self.dispatch_ns = None
        self.prefix = f"turns/{task['task_id']}-{arm}"
        self.results = []
        self.generations = set()
        if not replay:
            for directory in (self.root, self.mirror):
                (directory/self.prefix).mkdir(parents=True, exist_ok=False)

    def _path(self, name, directory=None):
        return (directory or self.root)/self.prefix/name

    def _save(self, name, data):
        body = data if type(data) is bytes else canonical(data)
        if self.replay:
            if not self._path(name).is_file() or self._path(name).read_bytes() != body:
                raise ValueError("REPLAY_ARTIFACT_MISMATCH:" + name)
            return
        for directory in (self.root, self.mirror):
            path = self._path(name, directory)
            path.parent.mkdir(parents=True, exist_ok=True)
            write_new(path, body)

    def configure(self, stage_id, failure_codes, candidate_sha256):
        self.number += 1
        self.stage_id = stage_id
        accepted = None
        if stage_id == "P4_CHALLENGE":
            if candidate_sha256 not in self.candidates:
                raise ValueError("CHALLENGE_CANDIDATE_NOT_RETAINED")
            retained = self.candidates[candidate_sha256]
            # Recheck the original exact candidate bytes before challenge.
            checked = retained["turn"].check_completion(retained["text"],
                judges=((CHECKER_ID, self.judge.as_judge(self.task)),), require_checker=True)
            if checked["status"] != "HOST_ACCEPTED":
                raise ValueError("CHALLENGE_CANDIDATE_REPLAY_FAILED")
            accepted = retained["answer"]
        self.target = candidate_sha256
        feedback = self.study["feedback"]
        carried = (self.last_residuals if feedback == "residuals" and failure_codes
                   and self.arm != "A" and stage_id != "P4_CHALLENGE" else ())
        self.turn = participant_turn(self.task, self.arm, self.number, stage=stage_id,
            codes=failure_codes, history=self.history if self.arm == "A" else (),
            accepted=accepted, refusal_disabled=self.refusal_disabled,
            residuals=carried, feedback=feedback)

    def assemble(self, feedback):
        if feedback is not None:
            raise ValueError("UNTRUSTED_FREE_TEXT_FEEDBACK")
        return self.turn.prompt

    def prepare(self, prompt):
        request = CandidateRequest(prompt.system, prompt.user,
            decoding=DecodingParamsV1(allow_fallbacks=False, require_parameters=True,
                thinking=self.study["thinking"], effort=self.study["effort"],
                response_format=structured_format(prompt.response_schema)))
        if request.estimated_payload_bytes() > 60000:
            raise ValueError("SHORT_CONTEXT_PRICE_BOUND")
        body = build_anthropic_body(request, model=self.model, max_tokens=self.study["max_output_tokens"])
        if self.replay:
            saved = json.loads(self._path(f"stage_{self.number}/reservation.json").read_bytes())
            quote = saved["quoted_microusd"]
        else:
            quote, _ = self.gateway._quote(request)
        return PfpPreparedStage(request, body, quote)

    def reserve(self, stage, amount):
        self.action = f"{self.task['task_id']}:{self.arm}:{stage}"
        self._save(f"stage_{stage}/reservation.json", dict(action=self.action, quoted_microusd=amount,
            hold_owner="canonical EstimatedBudgetGateway; monetary hold occurs there before HTTP",
            stage_id=self.stage_id, pfp_binding=self.turn.binding))

    def record_request(self, stage, prepared):
        self._save(f"stage_{stage}/request.json", prepared.wire_body)

    def dispatch(self, prepared):
        self.verify_sources()
        if self.replay:
            return self._path(f"stage_{self.number}/provider_response.json").read_bytes()
        started = time.monotonic_ns()
        result = self.gateway.for_action(self.action).complete_result(
            prepared.payload, provider=Provider.ANTHROPIC, model=self.model)
        self.dispatch_ns = time.monotonic_ns() - started
        if isinstance(result, Err):
            try:
                raw = self.gateway.raw_reply(self.action)
                self._save(f"stage_{self.number}/failed_provider_response.json", raw)
            except (KeyError, ValueError, OSError):
                pass
            raise RuntimeError("PROVIDER_ACTION_REFUSED:" + result.error.code)
        self.outcome = result.value
        if self.outcome.state != "CompletedRatedEstimate":
            self._save(f"stage_{self.number}/unsettled_provider_response.json", self.outcome.reply_bytes)
            raise RuntimeError("UNSETTLED_PROVIDER_ACTION:" + self.outcome.state)
        if self.gateway.raw_reply(self.action) != self.outcome.reply_bytes:
            raise ValueError("PROVIDER_CUSTODY_MISMATCH")
        return self.outcome.reply_bytes

    def record_raw(self, stage, raw):
        self._save(f"stage_{stage}/provider_response.json", raw)

    def _check_challenge(self, answer):
        target = self.candidates[self.target]["answer"]
        control = self.judge.check(self.task, answer["control"])
        control = deepcopy(control)
        attack = deepcopy(self.judge.check(self.task, answer["attack"]))
        valid_control = answer["control"] == target and control["accepted"]
        mutated = mathematical_mutation(answer["control"], answer["attack"])
        survived = (answer["kind"] == "DECOY" and valid_control and mutated
                    and attack["gates"]["G3_WITNESS"] == "FAIL"
                    and all(attack["gates"][g] == "PASS" for g in
                            ("G1_SCHEMA", "G2_COCHAIN", "G4_COUNTERMODEL", "G5_SCOPE")))
        contradiction = False
        if valid_control and attack["accepted"]:
            a, b = target, answer["attack"]
            if a["status"] != b["status"]:
                contradiction = True
            elif a["status"] == "SOLVED":
                contradiction = tuple(exact(a["certificates"][0][k]) for k in ("phi1", "gamma2")) != tuple(
                    exact(b["certificates"][0][k]) for k in ("phi1", "gamma2"))
        self.challenge = dict(candidate_sha256=self.target, valid_control=valid_control,
            control_replayed=True, attack_replayed=True, outcome="SURVIVED" if survived else "UNRESOLVED",
            control_report=control, attack_report=attack, single_coordinate_mutation=mutated,
            checker_contradiction=contradiction)
        return survived, "ACTUAL_CONTROL_AND_ATTACK_REPLAYED"

    def grade(self, raw):
        wire = json.loads(raw)
        candidate = parse_anthropic_response(wire, fallback_model=self.model, transport="live")
        if candidate.model != self.model or candidate.generation_id in self.generations:
            raise ValueError("PROVIDER_IDENTITY_MISMATCH")
        self.generations.add(candidate.generation_id)
        self.challenge = None
        self.judge.last_report = None
        judge = (lambda _case, answer: self._check_challenge(answer)) if self.stage_id == "P4_CHALLENGE" else self.judge.as_judge(self.task)
        checked = self.turn.check_completion(candidate.content, judges=((CHECKER_ID, judge),), require_checker=True)
        sha = digest(candidate.content.encode())
        if self.stage_id == "P4_CHALLENGE":
            checked["challenge"] = deepcopy(self.challenge)
            if self.challenge is not None and self.challenge["checker_contradiction"]:
                checked.update(status="CHECKER_DEFECT", failure_class="CONTRADICTORY_MATHEMATICAL_ACCEPTANCES")
        else:
            self.latest_answer = checked.get("answer")
            if checked["schema_valid"] and self.judge.last_report is not None:
                checked["mathematical_check"] = deepcopy(self.judge.last_report)
                checked["gate_failures"] = list(self.judge.last_report["gate_failures"])
            else:
                checked["gate_failures"] = ["G1_SCHEMA"]
            checked["action"] = self.latest_answer.get("action") if type(self.latest_answer) is dict else None
            if checked["status"] in ("HOST_ACCEPTED", "TYPED_REFUSAL"):
                self.selected_sha = sha
                self.candidates[sha] = dict(answer=deepcopy(self.latest_answer), text=candidate.content, turn=self.turn)
                checked["candidate_sha256"] = sha
                if checked["status"] == "TYPED_REFUSAL":
                    checked["refusal_predicate_checked"] = self.judge.last_report["gates"]["G4_COUNTERMODEL"] == "PASS"
            feedback = "ACCEPT" if checked["status"] == "HOST_ACCEPTED" else (
                "REFUSAL_ACCEPT" if checked["status"] == "TYPED_REFUSAL" else checked["gate_failures"])
            row = dict(proposal=candidate.content, tool_result=feedback)
            if self.study["feedback"] == "residuals":
                tokens = self._residuals(candidate.content, checked)
                checked["host_residuals"] = list(tokens)
                self.last_residuals = tokens
                if checked["status"] == "CHECKER_DEFECT":
                    feedback = None
                row["residuals"] = list(tokens)
            if self.arm == "A" and feedback is not None:
                self.history.append(row)
        rated = rate_anthropic_usage(wire, self.price)
        receipt = PfpStageReceipt(dict(result=checked, generation_id=candidate.generation_id,
            model=candidate.model, provider="anthropic", usage=wire["usage"], cost_microusd=micro(rated),
            rated_cost_usd=rated, cost_basis="anthropic-standard-rated-v1", provider_reported_cost_usd=None,
            finish_reason=wire.get("stop_reason"), stage_id=self.stage_id,
            completion_sha256=sha, wire_sha256=digest(raw), authority_effect="None"))
        self.results.append(receipt.data)
        return receipt

    def _residuals(self, content, checked):
        """Value-free residuals for the candidate just graded (v9 feedback).

        An accepted candidate must have none; residuals on an accepted
        candidate are an independent contradiction and stop the study. A
        rejection the residual predicates cannot name gets one fallback token.
        """
        try:
            envelope = json.loads(content)
        except (TypeError, ValueError):
            return ("G1_SCHEMA:envelope:json:NOT_PARSEABLE",)
        if type(envelope) is not dict:
            return ("G1_SCHEMA:envelope:json:NOT_AN_OBJECT",)
        binding_ok = (set(envelope) == {"task_id", "attempt_id", "input_sha256", "answer"}
                      and all(envelope.get(k) == self.turn.binding[k] for k in ("task_id", "attempt_id", "input_sha256")))
        tokens = residuals(self.task, envelope.get("answer"), envelope_binding_ok=binding_ok)
        accepted = checked["status"] in ("HOST_ACCEPTED", "TYPED_REFUSAL")
        if accepted and tokens:
            checked.update(status="CHECKER_DEFECT", failure_class="RESIDUALS_ON_ACCEPTED_CANDIDATE")
        elif not accepted and not tokens:
            tokens = ("G3_WITNESS:answer:certificate:NATIVE_REJECTED",)
        return tokens

    def record_receipt(self, stage, receipt, elapsed):
        # Latency is observed once, excluded from deterministic checker replay.
        if not self.replay:
            if self.study["version"] == "v8":
                self._save(f"stage_{stage}/latency.json", dict(seconds=elapsed))
            else:
                # Integer nanoseconds around the provider call; no float in v9 evidence.
                self._save(f"stage_{stage}/latency.json", dict(nanoseconds=self.dispatch_ns))
        self._save(f"stage_{stage}/receipt.json", receipt.data)

    def settle(self, stage, receipt, reserve):
        if self.replay:
            return
        claim = self.gateway.action(self.action)
        if (claim["state"] != "settled" or claim["rated_microusd"] != receipt.data["cost_microusd"]
                or claim["generation_id"] != receipt.data["generation_id"]):
            raise ValueError("CANONICAL_ACCOUNTING_MISMATCH")
        self._save(f"stage_{stage}/canonical_action.json", claim)

    def record_failure(self, stage, failure):
        self._save(f"stage_{stage}/failure.json", failure)

    def observe(self, stage, receipt):
        pass

    def summarize(self, summary):
        final = deepcopy(summary)
        final.update(task_id=self.task["task_id"], arm=self.arm,
            final_candidate_sha256=self.selected_sha if summary["status"] in ("HOST_ACCEPTED", "TYPED_REFUSAL") else None,
            mathematical_candidate_sha256=self.selected_sha,
            final_proposal=deepcopy(self.latest_answer), calls=len(self.results),
            native_certificate_queries=len(self.judge.native.receipts),
            cost_basis="anthropic-standard-rated-v1", provider_reported_cost_usd=None)
        self._save("summary.json", final)
        self.summary = final
