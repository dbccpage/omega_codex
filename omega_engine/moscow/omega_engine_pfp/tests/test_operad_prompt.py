r"""Coloured operad prompt checks, owned by the Rust runtime.

The rules live in ``omega_symbol_game_runtime::operad`` and are reached
through the host actions ``operad_validate_prompt``, ``operad_graft_slot``,
``operad_evaluate_ideals`` and ``operad_check_annihilator``. Python only
shapes the wire. These tests replace the retired Python twin in
``omega_engine/moscow/operads/domain/pfp_operad`` and keep its behaviours:

- declared colours, immutable leaf spans with offsets [i, j];
- operators with input and output colours and an arity;
- slot grafting (\circ_i) refuses colour mismatches and out-of-range slots;
- congruence ideals project violations to a NullTree;
- an annihilator decoy needs a refutation witness that shows an inequality.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine.moscow.operads.ffi import RustOperadHost

SCHEMA = "omega.coda.categorical-operad-prompt.v2"
SOURCE = "x + 2*y = 5\n2*x - y = 0\nx + y"


@pytest.fixture(scope="module")
def host() -> RustOperadHost:
    if locate_host_binary().is_err:
        pytest.skip("native host has not been built")
    return RustOperadHost()


def _span(span_id: str, colour: str, content: str, start: int, end: int) -> dict[str, Any]:
    return {"id": span_id, "colour": colour, "content": content, "source_offsets": [start, end]}


def _operator(op_id: str, sources: list[str], target: str, arity: int) -> dict[str, Any]:
    return {"id": op_id, "source_colours": sources, "target_colour": target, "arity": arity}


def _leaf(span: dict[str, Any]) -> dict[str, Any]:
    return {"type": "leaf", "span": span}


def _node(operator: dict[str, Any], children: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    return {"type": "node", "operator": operator, "children": children or []}


def _prompt(**overrides: Any) -> dict[str, Any]:
    prompt: dict[str, Any] = {
        "schema_id": SCHEMA,
        "operad_meta": {"family_name": "test_family", "prompt_id": "P_TEST"},
        "colours": [
            {"id": colour, "carrier": "text"}
            for colour in ("RawTextSpan", "Equation", "IsolatedVariable", "RationalValue")
        ],
        "operands": [_span("span_1", "RawTextSpan", "x + 2*y = 5", 0, 11)],
        "operators": [_operator("parse_eq", ["RawTextSpan"], "Equation", 1)],
    }
    prompt.update(overrides)
    return prompt


def _record(result: Any) -> dict[str, Any]:
    assert result.is_ok, result
    return dict(result.unwrap())


def _ok(result: Any) -> Any:
    record = _record(result)
    assert record["success"], record.get("error")
    return record["result"]


def _refused(result: Any) -> str:
    record = _record(result)
    assert not record["success"], record.get("result")
    return str(record["error"])


def test_a_well_formed_prompt_validates(host):
    assert _ok(host.operad_validate_prompt(_prompt())) == {"valid": True}


def test_validation_refuses_an_unsupported_schema(host):
    assert _refused(host.operad_validate_prompt(_prompt(schema_id="unsupported.v0")))


def test_validation_refuses_an_operand_with_an_undeclared_colour(host):
    prompt = _prompt(operands=[_span("span_x", "TargetResult", "x + y", 24, 29)])
    assert "TargetResult" in _refused(host.operad_validate_prompt(prompt))


def test_validation_refuses_an_operator_arity_mismatch(host):
    prompt = _prompt(operators=[_operator("op_bad", ["Equation"], "IsolatedVariable", 2)])
    assert _refused(host.operad_validate_prompt(prompt))


def test_validation_refuses_inverted_span_offsets(host):
    prompt = _prompt(operands=[_span("span_inv", "RawTextSpan", "bad", 10, 5)])
    assert _refused(host.operad_validate_prompt(prompt))


def test_grafting_refuses_a_boundary_colour_mismatch(host):
    isolate = _operator("isolate_var", ["Equation"], "IsolatedVariable", 1)
    raw = _leaf(_span("raw_1", "RawTextSpan", "x + 2*y = 5", 0, 11))
    error = _refused(host.operad_graft_slot(_node(isolate), 0, raw))
    assert "colour" in error.lower()


def test_grafting_refuses_an_out_of_range_slot(host):
    isolate = _operator("isolate_var", ["Equation"], "IsolatedVariable", 1)
    equation = _leaf(_span("eq_1", "Equation", "x = 1", 0, 5))
    assert _refused(host.operad_graft_slot(_node(isolate), 1, equation))


def test_grafting_composes_parse_then_isolate(host):
    parse = _operator("parse_equation", ["RawTextSpan"], "Equation", 1)
    isolate = _operator("isolate_var", ["Equation"], "IsolatedVariable", 1)
    raw = _leaf(_span("raw_1", "RawTextSpan", "x + 2*y = 5", 0, 11))
    parsed = _ok(host.operad_graft_slot(_node(parse), 0, raw))
    assert parsed["type"] == "node"
    isolated = _ok(host.operad_graft_slot(_node(isolate), 0, parsed))
    assert isolated["type"] == "node"
    assert isolated["operator"]["target_colour"] == "IsolatedVariable"


def test_grafting_a_null_tree_absorbs_the_parent(host):
    add = _operator("add", ["RationalValue", "RationalValue"], "RationalValue", 2)
    null_child = {
        "type": "null_tree",
        "ideal_id": "IDEAL_EXACT_RATIONAL_DOMAIN",
        "reason": "float approximation detected",
        "target_colour": "RationalValue",
    }
    grafted = _ok(host.operad_graft_slot(_node(add), 0, null_child))
    assert grafted["type"] == "null_tree"


def _rational_ideal_tree(host, value: str) -> dict[str, Any]:
    prompt = _prompt(
        congruence_ideals=[
            {
                "id": "IDEAL_EXACT_RATIONAL_DOMAIN",
                "target_colour": "RationalValue",
                "assertion": "exact rational, never a decimal approximation",
            }
        ]
    )
    leaf = _leaf(_span("r", "RationalValue", value, 0, len(value)))
    return _ok(
        host.operad_evaluate_ideals(
            prompt, leaf, witnesses_valid=True, rational_values={"r": value}
        )
    )


@pytest.mark.parametrize("value", ["2.5", "0.001", "1e-5"])
def test_a_decimal_rational_value_projects_to_a_null_tree(host, value):
    tree = _rational_ideal_tree(host, value)
    assert tree["type"] == "null_tree"
    assert tree["ideal_id"] == "IDEAL_EXACT_RATIONAL_DOMAIN"


@pytest.mark.parametrize("value", ["1", "-5", "3/4", "-7/11"])
def test_an_exact_rational_value_is_admitted(host, value):
    assert _rational_ideal_tree(host, value)["type"] == "leaf"


def _decoy() -> dict[str, Any]:
    return {
        "id": "AB_FALSE_CERTAINTY_DECOY",
        "description": "Catches false decoy candidate",
        "decoy_candidate": {"bindings": {"x": "3", "y": "0"}},
        "refutation_witness": {
            "equation": "x + 2*y = 5",
            "evaluation": "3 + 2*(0) = 3 != 5",
            "action": "annihilate_tree",
        },
    }


def test_a_candidate_unlike_the_decoy_is_irrelevant(host):
    result = _ok(host.operad_check_annihilator(_decoy(), {"x": "1", "y": "2"}))
    assert result == "Irrelevant"


def test_a_decoy_match_without_refutation_is_refused(host):
    error = _refused(host.operad_check_annihilator(_decoy(), {"x": "3", "y": "0"}))
    assert "AB_FALSE_CERTAINTY_DECOY" in error


def test_a_refutation_without_an_inequality_is_refused(host):
    witness = {"equation": "x + 2*y = 5", "evaluation": "looks fine"}
    assert _refused(
        host.operad_check_annihilator(
            _decoy(), {"x": "3", "y": "0"}, refutation_witness=witness
        )
    )


def test_a_genuine_refutation_neutralizes_the_decoy(host):
    witness = _decoy()["refutation_witness"]
    result = _ok(
        host.operad_check_annihilator(
            _decoy(), {"x": "3", "y": "0"}, refutation_witness=witness
        )
    )
    assert result["Neutralized"]["decoy_id"] == "AB_FALSE_CERTAINTY_DECOY"
    assert result["Neutralized"]["witness_evaluation"] == "3 + 2*(0) = 3 != 5"


def _span_ideal_tree(host, span: dict[str, Any], document: str) -> dict[str, Any]:
    prompt = _prompt(
        congruence_ideals=[
            {
                "id": "IDEAL_SPAN_IMMUTABLE",
                "target_colour": "RawTextSpan",
                "assertion": "leaf spans are byte-identical to the source",
            }
        ]
    )
    return _ok(
        host.operad_evaluate_ideals(
            prompt, _leaf(span), witnesses_valid=True, source_document=document
        )
    )


def test_a_leaf_span_that_matches_the_source_is_kept(host):
    span = _span("span_1", "RawTextSpan", "x + 2*y = 5", 0, 11)
    assert _span_ideal_tree(host, span, SOURCE)["type"] == "leaf"


def test_a_mutated_leaf_span_projects_to_a_null_tree(host):
    span = _span("span_mut", "RawTextSpan", "x + 2*y = 6", 0, 11)
    tree = _span_ideal_tree(host, span, SOURCE)
    assert tree["type"] == "null_tree"
    assert tree["ideal_id"] == "IDEAL_SPAN_IMMUTABLE"


def test_a_multibyte_leaf_span_is_checked_in_utf8_bytes(host):
    # Native offsets count UTF-8 bytes. The retired Python twin counted characters.
    document = "∫_0^∞ e^{-x} dx = 1\n日本語テキスト"
    content = "∫_0^∞ e^{-x} dx = 1"
    span = _span("span_integral", "RawTextSpan", content, 0, len(content.encode()))
    assert _span_ideal_tree(host, span, document)["type"] == "leaf"


def test_offsets_inside_a_multibyte_character_are_refused_not_a_crash(host):
    document = "∫_0^∞ e^{-x} dx = 1"
    span = _span("span_split", "RawTextSpan", "_", 1, 4)
    tree = _span_ideal_tree(host, span, document)
    assert tree["type"] == "null_tree"
    assert "UTF-8 character boundaries" in tree["reason"]


def test_validation_pins_operands_to_a_text_source_document(host):
    assert _ok(host.operad_validate_prompt(_prompt(source_document=SOURCE))) == {"valid": True}
    tampered = _prompt(
        source_document=SOURCE,
        operands=[_span("span_1", "RawTextSpan", "x + 2*y = 6", 0, 11)],
    )
    assert "span content mismatch" in _refused(host.operad_validate_prompt(tampered))


def test_validation_refuses_an_occurrence_of_an_undeclared_operator(host):
    prompt = _prompt(occurrences=[{"occurrence_id": "occ_1", "operator_ref": "op_missing"}])
    assert "undeclared operator" in _refused(host.operad_validate_prompt(prompt))
    declared = _prompt(occurrences=[{"occurrence_id": "occ_1", "operator_ref": "parse_eq"}])
    assert _ok(host.operad_validate_prompt(declared)) == {"valid": True}
