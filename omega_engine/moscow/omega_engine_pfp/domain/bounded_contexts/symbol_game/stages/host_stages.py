"""Host stage rules of the staged PFP pipeline: admit, selection, receipt and hand-off.

AuthorityEffect: None.

Stage 1 admission, stage 8 selection and the stage 9 terminal are decided in the
native host action ``pfp_host_stage`` (``omega_symbol_game_runtime::pfp_gate::host_stages``).
This module reads the host facts, validates the stage 7 replay record, sends the facts as
tagged values and assembles the stage records. None reads a model field as a verdict, and
none authorizes anything. A host failure raises ``HostWireUnavailable``; there is no
Python fallback.
"""

from __future__ import annotations

from typing import Any, Dict, Mapping, Optional, Tuple

from pydantic import ValidationError

from omega_engine_pfp.domain.bounded_contexts.verification.contracts.pfp_runtime import (
    PfpPipelineFailure,
)
from omega_engine_pfp.domain.shared_kernel.result import TerminalStatus

from .host_wire import _invoke, _tag, _untag
from .stages import ChallengeReplay, ReplayOutcome, Stage8Response

ACTION = "pfp_host_stage"
DECLARATION_KEYS: Tuple[str, ...] = ("grammar", "equality_test", "coefficient_profile")

Responses = Mapping[int, Mapping[str, Any]]
_PY_ERRORS = {"TypeError": TypeError, "KeyError": KeyError}


def _bound(stage: int, demo_id: str) -> Dict[str, Any]:
    return {"stage": stage, "demo_id": demo_id, "authority_effect": "None", "derived_under_policy": "SPK-001"}


def _plain(value: Any) -> Any:
    return dict(value) if isinstance(value, Mapping) and type(value) is not dict else value


def _decide(payload: Dict[str, Any]) -> Dict[str, Any]:
    answer = _invoke(payload, ACTION)
    error = _PY_ERRORS.get(answer.get("py_error"))
    if error is not None:
        raise error(answer.get("detail"))
    return answer


def host_passed(responses: Responses) -> bool:
    host = responses.get(5, {})
    return host.get("host_verdict") == "PASS" and host.get("exact_checks_passed") is True


def challenge_replay(responses: Responses) -> Optional[ChallengeReplay]:
    """The stage 7 replay record, validated again on read; None when stage 7 has not run."""
    data = responses.get(7)
    if type(data) is not dict or "host_replay" not in data:
        return None
    try:
        return ChallengeReplay.model_validate(data["host_replay"])
    except ValueError as exc:
        raise PfpPipelineFailure("HOST_CHECK_FAILED", f"Invalid host replay record: {exc}", 7) from exc


def _replay_facts(replay: Optional[ChallengeReplay]) -> Optional[Dict[str, Any]]:
    if replay is None:
        return None
    return {"checked_count": replay.checked_count, "has_obstruction": bool(replay.obstruction_indices)}


def stage_request(operation: str, demo_id: str, responses: Any = None, declaration: Any = None,
                  repair: Any = None, obligation_rules: Any = None) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """The native request for one stage rule and the roots its answer refers into."""
    if operation == "declaration_problems":
        return {"operation": operation, "declaration": _tag(declaration)}, {"declaration": declaration}
    if operation == "admit":
        repair = _plain(repair)
        roots = {"declaration": declaration, "repair": repair}
        return {"operation": operation, "declaration": _tag(declaration), "repair": _tag(repair)}, roots
    host = _plain(responses.get(5, {}))
    replay = challenge_replay(responses)
    if operation == "select":
        obstructed = [] if replay is None else [
            w.candidate_id for w in replay.witnesses if w.outcome is ReplayOutcome.OPEN_OBSTRUCTION]
        roots = {"host": host, "obstructed": obstructed}
        return {"operation": operation, "host": _tag(host), "obstructed": _tag(obstructed)}, roots
    admission = _plain(responses.get(1, {}))
    request = {"operation": operation, "host": _tag(host), "admission": _tag(admission),
               "replay": _replay_facts(replay)}
    if operation == "receipt":
        request["rule_keys"] = [str(key) for key in obligation_rules]
    return request, {"host": host, "admission": admission}


def declaration_problems(declaration: Any) -> list[str]:
    """What keeps a seed declaration from admission; empty when it admits."""
    request, roots = stage_request("declaration_problems", "", declaration=declaration)
    return [_untag(node, roots) for node in _decide(request)["problems"]]


def admit_record(demo_id: str, declaration: Any, repair: Optional[Mapping[str, Any]] = None) -> Dict[str, Any]:
    """Stage 1. Admit exactly when the declaration names a grammar, an equality test and a profile.

    With no `repair`, `declaration` is the seed's own. With a `repair` (a validated stage 1 model
    turn), the declaration is the one the model proposed, and the model must also have proposed
    admission with nothing missing. A repaired declaration is admitted as a remaining obligation,
    not as a seed fact.
    """
    request, roots = stage_request("admit", demo_id, declaration=declaration, repair=repair)
    answer = _decide(request)
    return {
        **_bound(1, demo_id),
        "status": answer["status"],
        **{key: _untag(node, roots) for key, node in answer["values"]},
        "missing_declarations": [_untag(node, roots) for node in answer["missing_declarations"]],
        "declaration_source": answer["declaration_source"],
        "repair": None if repair is None else dict(repair),
    }


def selection_record(demo_id: str, responses: Responses) -> Dict[str, Any]:
    """Stage 8. Survivors are the stage 5 survivors less every candidate with an open obstruction.

    One survivor is selected and none is a rejection. More than one needs a selector model turn,
    which this version refuses rather than choosing by position.
    """
    if not host_passed(responses):
        raise PfpPipelineFailure("HOST_CHECK_FAILED", "SELECTION_WITHOUT_HOST_PASS", 8)
    request, roots = stage_request("select", demo_id, responses)
    answer = _decide(request)
    if "failure" in answer:
        raise PfpPipelineFailure(answer["failure"]["code"], answer["failure"]["message"], 8)
    survivors = [_untag(node, roots) for node in answer["survivors"]]
    try:
        return Stage8Response(
            demo_id=demo_id,
            disposition=answer["disposition"],
            selected_candidate_id=_untag(answer["selected_candidate_id"], roots),
            survivors=survivors,
            rule=answer["rule"],
        ).model_dump(mode="json")
    except ValidationError as exc:
        raise PfpPipelineFailure("SCHEMA_VIOLATION", f"Selection record refused: {exc}", 8) from exc


def receipt_terminal(responses: Responses) -> Tuple[str, Tuple[str, ...]]:
    """Stage 9. The terminal and the remaining obligation codes, from host facts only."""
    request, _ = stage_request("receipt_terminal", "", responses)
    answer = _decide(request)
    return answer["terminal"], tuple(answer["obligations"])


def receipt_record(demo_id: str, responses: Responses, obligation_rules: Mapping[str, str]) -> Dict[str, Any]:
    """Stage 9 record; each obligation carries its kill-condition refusal-map key."""
    request, _ = stage_request("receipt", demo_id, responses, obligation_rules=obligation_rules)
    answer = _decide(request)
    if "failure" in answer:
        raise PfpPipelineFailure(answer["failure"]["code"], answer["failure"]["message"], 9)
    return {
        **_bound(9, demo_id),
        "terminal": answer["terminal"],
        "remaining_obligations": [
            {"code": code, "refusal_map_key": obligation_rules[code]} for code in answer["obligations"]],
        "diagnostic_only": answer["diagnostic_only"],
    }


def hand_off_record(demo_id: str, receipt: Mapping[str, Any], routing: Mapping[str, str]) -> Dict[str, Any]:
    """Stage 10. The packet a later consumer reads: terminal, routing terminal, obligations, no token."""
    terminal = receipt["terminal"]
    status = TerminalStatus.__members__.get(terminal)
    if status is None or status.value not in routing:
        raise PfpPipelineFailure("SCHEMA_VIOLATION", f"HAND_OFF_TERMINAL_UNROUTED: {terminal}", 10)
    return {
        **_bound(10, demo_id),
        "terminal": terminal,
        "routing_terminal": routing[status.value],
        "remaining_obligations": [dict(item) for item in receipt["remaining_obligations"]],
        "authorized_by": None,
    }
