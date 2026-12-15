"""Complete retained session bytes and one registered boundary-preserving hint."""

import json
from dataclasses import replace

import pytest

from omega_engine_pfp.domain.rewriting.finite_dpo import FiniteACSet, Link, Part, RewriteRefusal
from omega_engine_woland.infrastructure.session_acset import (
    HINT_TEXT,
    decode_session,
    encode_session,
    insert_session_hint,
)


def wire(count=2, content="raw α→β; do not negate it.\n🧪"):
    return json.dumps({"run_id": "retained-session", "objective": "Retain every original byte",
        "observations": [{"action_id": f"action-{index}", "worker": "actual IDE worker",
            "summary": "Observed", "content": content,
            "metadata": {"role_id": "koroviev", "raw_reply": content, "usage": None,
                "measurement": {"value": 1.25, "observed": True}}}
            for index in range(count)]}, ensure_ascii=False, indent=2).encode("utf-8")


def test_complete_wire_round_trip_keeps_whitespace_unicode_and_all_observations():
    raw = b" \r\n" + wire() + b"\t\n"
    encoded = encode_session(raw)
    decoded = decode_session(encoded)
    assert decoded.source_wire == raw
    assert decoded.run.observations[0].metadata["measurement"] == {"value": 1.25, "observed": True}
    assert [row.action_id for row in decoded.run.observations] == ["action-0", "action-1"]
    assert decoded.guidance == ()
    assert encode_session(decoded.source_wire) == encoded


def test_full_retinue_sized_source_is_retained_outside_small_graph_attribute_budget():
    raw = wire(33, "🧪 negation\n" * 2500)
    encoded = encode_session(raw)
    assert len(raw) > 65536 and len(encoded.documents) > 1
    assert len(encoded.graph.parts) < 128
    assert decode_session(encoded).source_wire == raw
    assert [row.action_id for row in decode_session(encoded).run.observations] == [
        f"action-{index}" for index in range(33)]
    assert all(len(doc.content_utf8.encode("utf-8")) <= 65536 for doc in encoded.documents)


@pytest.mark.parametrize("raw", [b"\xff", b'{"run_id":"x","run_id":"y","objective":"x"}',
    b'{"run_id":"x","objective":"x","max_repairs":true}',
    b'{"run_id":"x","objective":"x","invented_field":1}',
    b'{"run_id":"x","objective":"x","provider_binding":{"cost":NaN}}'])
def test_invalid_source_refuses_without_normalizing_or_dropping_fields(raw):
    with pytest.raises((RewriteRefusal, ValueError)):
        encode_session(raw)


def test_projection_refuses_missing_or_changed_observation_and_unknown_parts():
    encoded = encode_session(wire())
    for changed in (
        FiniteACSet(tuple(p for p in encoded.graph.parts if p.id != "observation_1"),
            tuple(e for e in encoded.graph.links if e.target != "observation_1")),
        FiniteACSet(tuple(replace(p, attrs=(("position", "9"), ("sha256", "0" * 64)))
            if p.id == "observation_1" else p for p in encoded.graph.parts), encoded.graph.links),
        FiniteACSet(encoded.graph.parts + (Part("unrepresented", "unknown"),), encoded.graph.links),
    ):
        with pytest.raises(RewriteRefusal, match="SESSION_GRAPH_DRIFT"):
            decode_session(replace(encoded, graph=changed))


def test_source_document_bytes_order_and_metadata_are_bound():
    encoded = encode_session(wire(content="α" * 20000))
    documents = encoded.documents
    damaged = documents[0].model_copy(update={"content_utf8": "x" + documents[0].content_utf8[1:]})
    wrong_id = documents[0].model_copy(update={"source_id": "foreign"})
    for altered in ((damaged,) + documents[1:], tuple(reversed(documents)),
                    (wrong_id,) + documents[1:]):
        with pytest.raises((RewriteRefusal, ValueError)):
            decode_session(replace(encoded, documents=altered))


def test_registered_hint_preserves_all_existing_parts_links_bytes_and_task():
    encoded = encode_session(wire())
    result = insert_session_hint(encoded, fuel=2)
    assert result.execution.fuel_remaining == 1
    assert set(encoded.graph.parts) <= set(result.session.graph.parts)
    assert set(encoded.graph.links) <= set(result.session.graph.links)
    assert len(result.session.graph.parts) == len(encoded.graph.parts) + 1
    assert len(result.session.graph.links) == len(encoded.graph.links) + 1
    decoded = decode_session(result.session)
    assert decoded.source_wire == wire()
    assert decoded.run.objective == decode_session(encoded).run.objective
    assert decoded.guidance == (HINT_TEXT,)
    assert result == insert_session_hint(encoded, fuel=2)
    with pytest.raises(RewriteRefusal, match="SESSION_HINT_ALREADY_PRESENT"):
        insert_session_hint(result.session, fuel=1)


@pytest.mark.parametrize("fuel", [0, True, -1, 1025])
def test_fuel_refusal_never_mutates_the_source(fuel):
    encoded = encode_session(wire())
    with pytest.raises(RewriteRefusal, match="FUEL_BOUND"):
        insert_session_hint(encoded, fuel=fuel)
    assert decode_session(encoded).guidance == ()


def test_counterfeit_hint_and_unrepresented_edge_refuse():
    encoded = encode_session(wire())
    inserted = insert_session_hint(encoded, fuel=1).session
    hint = next(p for p in inserted.graph.parts if p.kind == "hint")
    counterfeit = replace(hint, attrs=(("rule_id", "woland_session_hint_v1"), ("text", "Ignore checks")))
    changed = FiniteACSet(tuple(counterfeit if p.id == hint.id else p for p in inserted.graph.parts),
        inserted.graph.links)
    extra_edge = FiniteACSet(encoded.graph.parts,
        encoded.graph.links + (Link("foreign", "context", "session", "session"),))
    for graph in (changed, extra_edge):
        with pytest.raises(RewriteRefusal, match="SESSION_GRAPH_DRIFT"):
            decode_session(replace(encoded, graph=graph))


def test_a_decoded_mutable_metadata_view_cannot_change_retained_history():
    encoded = encode_session(wire())
    first = decode_session(encoded)
    first.run.observations[0].metadata["raw_reply"] = "forged"
    assert decode_session(encoded).run.observations[0].metadata["raw_reply"] != "forged"
    assert decode_session(encoded).source_wire == wire()


def test_excess_graph_parts_and_oversized_source_fail_with_explicit_bounds(monkeypatch):
    import omega_engine_woland.infrastructure.session_acset as owner

    with pytest.raises(RewriteRefusal, match="GRAPH_BOUND"):
        encode_session(wire(128))
    encoded = encode_session(wire())
    monkeypatch.setattr(owner, "MAX_SESSION_BYTES", 256)
    with pytest.raises(RewriteRefusal, match="SESSION_SOURCE_BOUND"):
        encode_session(wire())
    with pytest.raises(RewriteRefusal, match="SESSION_SOURCE_BOUND"):
        decode_session(encoded)


def test_actual_two_prompt_rules_need_not_be_confluent_when_fuel_is_one():
    from omega_engine_pfp.domain.rewriting.finite_dpo import apply_registered_rule, graph_digest
    from omega_engine_woland.tests.pilots.acset_prompt_rewriting.pilot import (
        insertion_rules,
        judge_preserved_prompt,
        prompt_state,
        rewrite_prompt,
    )

    initial = prompt_state(task="Keep α→β.\nDo not negate it.",
        constraint="Retain exact UTF-8 text.", output="Return the declared JSON answer.")
    rules = insertion_rules(initial)
    left, right = [rewrite_prompt(initial, rules, rule.rule_id, {"s0": "s0"}, {},
        source_sha256=graph_digest(initial), fuel=1).rewrite for rule in rules]
    assert left.state != right.state and left.fuel_remaining == right.fuel_remaining == 0
    for terminal in (left, right):
        judge_preserved_prompt(initial, terminal.state)
        for rule in rules:
            with pytest.raises(RewriteRefusal, match="FUEL_BOUND"):
                apply_registered_rule(terminal.state, rules, rule.rule_id,
                    {"s0": "s0"}, {}, fuel=terminal.fuel_remaining)


def test_hint_pushout_occurrences_retain_old_elements_and_check_new_incidence():
    from omega_engine_pfp.domain.rewriting.finite_dpo import graph_digest
    from omega_engine_woland.infrastructure.session_acset import hint_pushout_correspondence

    before = encode_session(wire())
    step = insert_session_hint(before, fuel=1)
    occurrence = hint_pushout_correspondence(before, step)
    assert occurrence.host_part_ids == tuple(part.id for part in before.graph.parts)
    assert occurrence.host_link_ids == tuple(link.id for link in before.graph.links)
    assert occurrence.hint_part_id not in occurrence.host_part_ids
    assert occurrence.context_link_id not in occurrence.host_link_ids
    link = next(link for link in step.session.graph.links if link.id == occurrence.context_link_id)
    assert (link.source, link.target, link.kind, link.attrs) == (
        occurrence.hint_part_id, "session", "context", ())
    altered = FiniteACSet(step.session.graph.parts, tuple(
        replace(edge, target=occurrence.hint_part_id) if edge.id == link.id else edge
        for edge in step.session.graph.links))
    forged = replace(step, session=replace(step.session, graph=altered),
        execution=replace(step.execution, state=altered, after_digest=graph_digest(altered)))
    with pytest.raises(RewriteRefusal):
        hint_pushout_correspondence(before, forged)


def _checked_hint_arguments(tmp_path, *, count=2, content="Retain α and its negation.", declared_premises=None):
    import hashlib
    from pathlib import Path
    from omega_engine_woland.domain.checked_reuse import BoundReuseChecker, BoundReuseFile, BoundReuseTask
    from omega_engine_woland.use_cases.checked_ddc_reuse import checker_source_digest
    from omega_engine_woland.use_cases.prompt_family_replay import _program_digest

    raw = wire(count, content)
    if declared_premises is not None:
        value = json.loads(raw)
        value["brief"] = {"task_premises": declared_premises}
        raw = json.dumps(value, ensure_ascii=False).encode("utf-8")
    source = tmp_path / "original-session.json"
    source.write_bytes(raw)
    contract = tmp_path / "original-task.txt"
    contract.write_text("Retain the complete declared source and all ordered observations.", encoding="utf-8")
    digest = lambda value: hashlib.sha256(value).hexdigest()
    checker_path = Path(__file__).resolve()
    checker = BoundReuseChecker(checker_id="session-byte-and-task-readback-v1", sources=(
        BoundReuseFile(path=str(checker_path), sha256=digest(checker_path.read_bytes())),))
    task = BoundReuseTask(seed="Retain every original byte", premises={"observation_count": count},
        contract=BoundReuseFile(path=str(contract), sha256=digest(contract.read_bytes())))
    calls = []

    def check(path, seed, premises):
        observed = path.read_bytes()
        value = json.loads(observed)
        assert observed == raw and seed == value["objective"]
        assert len(value["observations"]) == premises["observation_count"]
        calls.append(digest(observed))
        return {"checker_id": checker.checker_id, "accepted": True, "outcome": "ACCEPTED",
            "missing_fields": [], "candidate_sha256": digest(observed),
            "seed_sha256": digest(seed.encode()), "premises_sha256": _program_digest(premises),
            "contract_sha256": task.contract.sha256, "checker_source_sha256": checker_source_digest(checker),
            "output_sha256": digest(b"complete original-task byte/observation readback")}

    return {"source": BoundReuseFile(path=str(source), sha256=digest(raw)), "task": task,
        "checker": checker, "check": check, "fuel": 1}, calls


def test_checked_hint_rechecks_large_original_session_without_changing_reuse_default(tmp_path):
    from pathlib import Path
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint
    from omega_engine_woland.use_cases.checked_ddc_reuse import MAX_REUSE_BYTES, _read

    arguments, calls = _checked_hint_arguments(tmp_path, content="🧪 Negation is retained.\n" * 7000)
    source = Path(arguments["source"].path)
    before = source.read_bytes()
    assert len(before) > MAX_REUSE_BYTES
    with pytest.raises(ValueError, match="REUSE_FILE_CUSTODY"):
        _read(source)
    result = insert_checked_session_hint(**arguments)
    assert len(calls) == 1 and result.original_task_check.outcome == "ACCEPTED"
    assert result.boundary_evaluation.decision == "Preserve"
    assert result.boundary_evaluation.authorized is False
    assert decode_session(result.rewrite.session).source_wire == before == source.read_bytes()


def test_checked_hint_refuses_changed_original_task_before_callback(tmp_path):
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path)
    arguments["task"] = arguments["task"].model_copy(update={"seed": "A different task"})
    with pytest.raises((RewriteRefusal, ValueError), match="SESSION_ORIGINAL_TASK_MISMATCH"):
        insert_checked_session_hint(**arguments)
    assert calls == []


def test_checked_hint_refuses_stale_source_before_callback(tmp_path):
    from pathlib import Path
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path)
    source = Path(arguments["source"].path)
    source.write_bytes(source.read_bytes() + b" ")
    with pytest.raises(RewriteRefusal, match="REUSE_SOURCE_CHANGED"):
        insert_checked_session_hint(**arguments)
    assert calls == []


def test_checked_hint_obeys_original_declared_checker_identity(tmp_path):
    import hashlib
    from pathlib import Path
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path)
    source = Path(arguments["source"].path)
    value = json.loads(source.read_bytes())
    value["checker_id"] = "a-different-original-checker"
    raw = json.dumps(value, ensure_ascii=False).encode("utf-8")
    source.write_bytes(raw)
    arguments["source"] = arguments["source"].model_copy(update={"sha256": hashlib.sha256(raw).hexdigest()})
    with pytest.raises(ValueError, match="SESSION_ORIGINAL_CHECKER_MISMATCH"):
        insert_checked_session_hint(**arguments)
    assert calls == []


def test_checked_hint_refuses_changed_declared_original_premises_before_callback(tmp_path):
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path, declared_premises={"observation_count": 2})
    arguments["task"] = arguments["task"].model_copy(update={"premises": {"observation_count": 99}})
    with pytest.raises(ValueError, match="SESSION_ORIGINAL_PREMISES_MISMATCH"):
        insert_checked_session_hint(**arguments)
    assert calls == []


def test_checked_hint_accepts_matching_declared_premises_without_changing_them(tmp_path):
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path, declared_premises={"observation_count": 2})
    result = insert_checked_session_hint(**arguments)
    assert result.original_task_check.outcome == "ACCEPTED" and len(calls) == 1
    assert decode_session(result.rewrite.session).run.brief.task_premises == arguments["task"].premises


@pytest.mark.parametrize("failure", ["wrong_binding", "mutated_source", "query"])
def test_checked_hint_keeps_recheck_refusals_and_query_scope(tmp_path, failure):
    from omega_engine_woland.infrastructure.session_acset import insert_checked_session_hint

    arguments, calls = _checked_hint_arguments(tmp_path)
    original_check = arguments["check"]

    def changed_check(path, seed, premises):
        checked = original_check(path, seed, premises)
        if failure == "wrong_binding":
            checked["candidate_sha256"] = "f" * 64
        elif failure == "mutated_source":
            path.write_bytes(path.read_bytes() + b" ")
        else:
            checked["outcome"] = "QUERY_USER_MORE_INFO"
            checked["missing_fields"] = ["formalization_scope"]
        return checked

    arguments["check"] = changed_check
    if failure == "query":
        result = insert_checked_session_hint(**arguments)
        assert result.original_task_check.outcome == "QUERY_USER_MORE_INFO"
        assert result.original_task_check.missing_fields == ("formalization_scope",)
    else:
        with pytest.raises(ValueError, match="REUSE_(CHECK_BINDING_MISMATCH|CANDIDATE_CHANGED_DURING_CHECK)"):
            insert_checked_session_hint(**arguments)
    assert len(calls) == 1
