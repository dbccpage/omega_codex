"""Adversarial preflight regressions; these tests do not certify native execution."""

from dataclasses import replace
from fractions import Fraction
from importlib import import_module
from pathlib import Path

import pytest

from omega_engine.moscow.operads.domain.prompt_hierarchy import (
    DerivationMapOperadReport,
    OperadPromptBinding,
    PromptGateReceipt,
    PromptTreeNode,
    PromptUri,
    collect_derivation_map_operads,
    evaluate_prompt_gates,
    load_prompt_node_from_binding_dict,
)
from omega_engine.moscow.operads.infrastructure.prompt_hierarchy.genesis_relational_derivation import (
    _diagnostic_reference_snapshot,
)

URI = "prompt://research/qm/task/stage/ID"


def node_for(binding: OperadPromptBinding) -> PromptTreeNode:
    return PromptTreeNode(uri=PromptUri.parse(URI), title="Diagnostic", operad_binding=binding)


@pytest.mark.parametrize("raw", [False, 0, "bad", [], ["bad"]])
def test_present_malformed_operad_binding_is_rejected(raw):
    with pytest.raises(ValueError):
        load_prompt_node_from_binding_dict({"prompt_uri": URI, "operad_binding": raw})


@pytest.mark.parametrize("field,value", [
    ("source_colours", "Code"),
    ("slot_to_colour", []),
    ("required_slot_pins", "pin"),
    ("cross_slot_equality_groups", [["a"]]),
    ("equivariant", "false"),
])
def test_parser_does_not_coerce_malformed_operad_fields(field, value):
    raw = {"operation_id": "op", "target_colour": "Receipt", field: value}
    with pytest.raises(ValueError):
        load_prompt_node_from_binding_dict({"prompt_uri": URI, "operad_binding": raw})


def test_nonnullary_signature_requires_complete_ordered_sources():
    with pytest.raises(ValueError):
        OperadPromptBinding("op", ("Code",), "Receipt")
    with pytest.raises(ValueError):
        OperadPromptBinding("op", ("Code", "Proof"), "Receipt", {"p": "Proof", "c": "Code"})
    binding = OperadPromptBinding("op", ("Code",), "Receipt", {"code": "Code"})
    receipt = evaluate_prompt_gates(node_for(binding), {})
    assert receipt.refusal_code == "OPERAD_MISSING_SOURCE_SLOT"
    assert receipt.residual_degrees_of_freedom == 1
    assert evaluate_prompt_gates(node_for(OperadPromptBinding("zero", (), "Receipt")), {}).passed


def test_binding_detaches_mutable_configuration_and_exposes_no_mutator():
    slots = {"code": "Code"}
    pins = ["pin"]
    groups = [["code", "proof"]]
    binding = OperadPromptBinding(
        "op", ["Code"], "Receipt", slots,
        required_slot_pins=pins, cross_slot_equality_groups=groups,
    )
    slots.clear()
    pins.clear()
    groups[0].clear()
    assert dict(binding.slot_to_colour) == {"code": "Code"}
    assert binding.required_slot_pins == ("pin",)
    assert binding.cross_slot_equality_groups == (("code", "proof"),)
    with pytest.raises(TypeError):
        binding.slot_to_colour["extra"] = "Proof"
    assert not evaluate_prompt_gates(node_for(binding), {}).passed


def test_candidate_cannot_supply_its_own_trusted_pin():
    node = node_for(OperadPromptBinding("op", (), "Receipt", required_slot_pins=("pin",)))
    payload = {"pin": Fraction(2), "slot_pins": {"pin": Fraction(2)}, "free_parameter_count": 0}
    assert evaluate_prompt_gates(node, payload).refusal_code == "DOF_TRUSTED_PINS_REQUIRED"
    assert evaluate_prompt_gates(
        node, payload, trusted_slot_pins={"pin": Fraction(1)}
    ).refusal_code == "DOF_UNPINNED_SUBCHANNEL_COMPENSATION"
    assert evaluate_prompt_gates(node, payload, trusted_slot_pins={"pin": Fraction(2)}).passed


@pytest.mark.parametrize("free", [None, False, 1, "0"])
def test_required_pins_need_explicit_integer_zero_free_parameters(free):
    node = node_for(OperadPromptBinding("op", (), "Receipt", required_slot_pins=("pin",)))
    payload = {"pin": 1, "slot_pins": {"pin": 1}, "free_parameter_count": free}
    receipt = evaluate_prompt_gates(node, payload, trusted_slot_pins={"pin": 1})
    assert receipt.refusal_code == "DOF_NONZERO_FREE_PARAMETERS"


@pytest.mark.parametrize("vacuous", [None, "", [], (), {}, False])
def test_vacuous_boundary_witness_is_refused_even_with_matching_reference(vacuous):
    node = node_for(OperadPromptBinding(
        "op", (), "Receipt", required_boundary_witness_slots=("boundary",),
    ))
    receipt = evaluate_prompt_gates(
        node, {"boundary": vacuous}, trusted_witnesses={"boundary": vacuous},
    )
    assert receipt.refusal_code == "DOF_SCALAR_PROXY_SUBSTITUTION"


def test_numeric_zero_boundary_can_be_meaningful_but_needs_reference():
    node = node_for(OperadPromptBinding(
        "op", (), "Receipt", required_boundary_witness_slots=("boundary",),
    ))
    assert evaluate_prompt_gates(node, {"boundary": 0}).refusal_code == "DOF_TRUSTED_WITNESS_REQUIRED"
    assert evaluate_prompt_gates(node, {"boundary": 0}, trusted_witnesses={"boundary": 0}).passed
    assert evaluate_prompt_gates(
        node, {"boundary": 1}, trusted_witnesses={"boundary": 0},
    ).refusal_code == "DOF_BOUNDARY_WITNESS_MISMATCH"


@pytest.mark.parametrize("witness", [None, "", [], (), {}])
def test_equal_vacuous_witnesses_are_not_evidence(witness):
    node = node_for(OperadPromptBinding(
        "op", (), "Receipt", cross_slot_equality_groups=(("code", "proof"),),
    ))
    payload = {"code": witness, "proof": witness}
    assert evaluate_prompt_gates(
        node, payload, trusted_witnesses=payload,
    ).refusal_code == "DOF_WITNESS_CERTIFICATE_DESYNCHRONIZATION"


def test_equal_fabricated_witnesses_do_not_replace_independent_reference():
    node = node_for(OperadPromptBinding(
        "op", (), "Receipt", cross_slot_equality_groups=(("code", "proof"),),
    ))
    candidate = {"code": (99,), "proof": (99,)}
    assert evaluate_prompt_gates(node, candidate).refusal_code == "DOF_TRUSTED_WITNESS_REQUIRED"
    assert evaluate_prompt_gates(
        node, candidate, trusted_witnesses={"code": (1,), "proof": (1,)},
    ).refusal_code == "DOF_WITNESS_CERTIFICATE_DESYNCHRONIZATION"


def test_reference_snapshot_detaches_nested_payload_before_overrides():
    node = node_for(OperadPromptBinding(
        "op", (), "Receipt", required_slot_pins=("pin",),
        required_boundary_witness_slots=("boundary",),
    ))
    payload = {"pin": [1], "slot_pins": {"pin": [1]}, "boundary": {"value": [2]},
               "free_parameter_count": 0}
    pins, witnesses = _diagnostic_reference_snapshot([node], {URI: payload})
    payload["pin"][0] = 9
    payload["slot_pins"]["pin"][0] = 9
    payload["boundary"]["value"][0] = 9
    assert pins == {URI: {"pin": [1]}}
    assert witnesses == {URI: {"boundary": {"value": [2]}}}
    report = collect_derivation_map_operads(
        [node], {URI: payload}, trusted_slot_pins_by_uri=pins,
        trusted_witnesses_by_uri=witnesses,
    )
    assert report.status == "REFUSED"


@pytest.mark.parametrize("suffix", ["\n", "\r\n", "/", "?query=1", "#fragment"])
def test_uri_requires_whole_input(suffix):
    with pytest.raises(ValueError):
        PromptUri.parse(URI + suffix)


def test_uri_direct_constructor_cannot_disagree_with_raw_spelling():
    uri = PromptUri.parse(URI)
    assert str(uri) == URI
    with pytest.raises(ValueError):
        replace(uri, domain="other")


def test_conflicting_operation_declaration_returns_refusal():
    first = node_for(OperadPromptBinding("same", (), "Receipt"))
    second = replace(first, uri=PromptUri.parse(URI + "/child"), operad_binding=OperadPromptBinding(
        "same", (), "Proof",
    ))
    report = collect_derivation_map_operads([first, second], {URI: {}, URI + "/child": {}})
    assert report.status == "REFUSED"
    assert report.refusal_code == "CONFLICTING_OPERATION_DECLARATION"


def test_domain_preflight_needs_no_filesystem_or_process_access(monkeypatch):
    def forbidden(*args, **kwargs):
        raise AssertionError("Domain preflight attempted external I/O")

    with monkeypatch.context() as patch:
        patch.setattr("builtins.open", forbidden)
        patch.setattr(Path, "open", forbidden)
        patch.setattr("subprocess.run", forbidden)
        node = load_prompt_node_from_binding_dict({
            "prompt_uri": URI,
            "operad_binding": {"operation_id": "op", "target_colour": "Receipt"},
        })
        assert evaluate_prompt_gates(node, {}).passed
        assert collect_derivation_map_operads([node], {URI: {}}).status == "PASS"


@pytest.mark.parametrize("fields", [
    {"status": "UNKNOWN"}, {"authority_effect": "Execute"},
    {"residual_degrees_of_freedom": 1}, {"refusal_code": "BAD"},
    {"anti_ops_fired": ("fired",)}, {"status": "REFUSED"},
    {"residual_degrees_of_freedom": False},
])
def test_receipt_cannot_contradict_status(fields):
    with pytest.raises(ValueError):
        PromptGateReceipt(**{"prompt_uri": URI, "status": "PASS", **fields})


def test_report_and_wire_contracts_are_preserved():
    report = collect_derivation_map_operads([], {})
    assert isinstance(report, DerivationMapOperadReport)
    with pytest.raises(ValueError):
        replace(report, status="PASS")
    wire = PromptGateReceipt(URI, "PASS").to_dict()
    assert set(wire) == {
        "schema_version", "prompt_uri", "status", "anti_ops_evaluated", "anti_ops_fired",
        "antibodies_evaluated", "antibodies_fired", "operad_operation_id",
        "residual_degrees_of_freedom", "refusal_code", "refusal_message", "authority_effect",
    }
    assert wire["schema_version"] == "omega.prompt_hierarchy.gate_receipt.v1"
    assert wire["authority_effect"] == "None"
    assert import_module("omega_engine.moscow.operads.domain.prompt_hierarchy.models").PromptUri is PromptUri
    assert import_module("omega_engine.moscow.operads.domain.prompt_hierarchy.evaluator").evaluate_prompt_gates is evaluate_prompt_gates
    assert import_module("omega_engine.moscow.operads.domain.prompt_hierarchy.parser").load_prompt_node_from_binding_dict is load_prompt_node_from_binding_dict
