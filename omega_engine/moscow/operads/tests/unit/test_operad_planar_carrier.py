"""Pin the planar carrier description and absent permutation action."""

import re
from pathlib import Path

import pytest

from omega_engine.moscow.operads.domain.operad.coloured_operad import ColouredOperad

DOMAIN = Path(__file__).resolve().parents[2] / "domain" / "operad"
CLAIM = re.compile(r"(?<!non-)\bsymmetric\b", re.I)


def test_domain_operad_modules_do_not_claim_symmetry() -> None:
    hits = [
        f"{path.name}:{number}"
        for path in sorted(DOMAIN.glob("*.py"))
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1)
        if CLAIM.search(line)
    ]
    assert hits == [], hits


def test_coloured_operad_has_no_permutation_action() -> None:
    assert not hasattr(ColouredOperad, "permute")




def _agents_composition_model():
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[5] / "omega_engine/moscow/operads/skill_operad/operad_data_type.py"
    spec = importlib.util.spec_from_file_location("ar011_agents_operad_data_type", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module.Composition


def _composition_models():
    from omega_engine.moscow.operads.skill_operad.data_types.composition import Composition
    return (Composition, _agents_composition_model())


@pytest.mark.parametrize("which", [0, 1])
def test_slot_zero_is_valid_for_both_models(which):
    model = _composition_models()[which]
    fields = dict(outer="a", inner="b", composite_id="c", type_valid=True,
                  source_colours=["State"], target_colour="State")
    assert model(slot=0, **fields).slot == 0


@pytest.mark.parametrize("which", [0, 1])
def test_negative_slot_is_refused_for_both_models(which):
    from pydantic import ValidationError
    model = _composition_models()[which]
    fields = dict(outer="a", inner="b", composite_id="c", type_valid=True,
                  source_colours=["State"], target_colour="State")
    with pytest.raises(ValidationError) as error:
        model(slot=-1, **fields)
    assert error.value.errors()[0]["type"] == "greater_than_equal"


def test_zero_based_law_is_parsed():
    from omega_engine.moscow.operads.domain.operad.law_audit import _parse_paths
    law = {"left_composite": "(a o_0 b) o_1 c", "right_composite": "a o_0 (b o_1 c)", "verified_equal_id": "abc"}
    assert _parse_paths(law) == ("a", 0, "b", 1, "c")


def test_one_based_shift_is_refused():
    from omega_engine.moscow.operads.domain.operad.law_audit import _parse_paths
    from omega_engine.moscow.operads.domain.operad.operad_audit_error import OperadAuditError
    law = {"left_composite": "(a o_1 b) o_1 c", "right_composite": "a o_1 (b o_1 c)", "verified_equal_id": "abc"}
    with pytest.raises(OperadAuditError) as error:
        _parse_paths(law)
    assert error.value.code == "INDEX_SHIFT"


def test_slot_yaml_mirrors_describe_zero_based_slots():
    root = Path(__file__).resolve().parents[5]
    paths = (
        root / "omega_engine_operads/skill_operad/yaml/operad_data_type.yaml",
        root / ".agents/skill_operads/data_types/operad_data_type.yaml",
        root / ".agents/skill_operads/operad_data_type.yaml",
    )
    import yaml

    for path in paths:
        text = path.read_text(encoding="utf-8")
        slot = yaml.safe_load(text)["$defs"]["Composition"]["properties"]["slot"]
        assert slot["minimum"] == 0, str(path)
        assert text.count("description: 0-indexed slot in outer operation.") == 1
        assert "description: 1-indexed slot in outer operation." not in text
