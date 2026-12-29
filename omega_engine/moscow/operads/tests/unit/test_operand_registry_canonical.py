import json
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator

from omega_engine.moscow.operads.skill_operad.operad_data_type import OperandRegistry, load_operad_file


ROOT = Path(__file__).resolve().parents[5]
OPERAD = ROOT / "omega_engine/moscow/operads" / "skill_operad"
HOST = ROOT / ".agents" / "skill_operads"


def test_operand_registry_is_well_formed_under_both_contracts():
    registry = OPERAD / "json" / "operand_registry.json"
    schema = yaml.safe_load((OPERAD / "yaml" / "operad_data_type.yaml").read_text(encoding="utf-8"))
    payload = json.loads(registry.read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    Draft202012Validator(schema).validate(payload)
    model = load_operad_file(registry)
    assert isinstance(model, OperandRegistry)
    assert model.authority_effect == "None"
    ids = [operand.operand_id for operand in model.operands]
    assert ids and len(ids) == len(set(ids))


def test_host_projection_matches_canonical_operad_assets():
    for canonical, host in (
        (OPERAD / "json" / "operand_registry.json", HOST / "operand_registry.json"),
        (OPERAD / "operad_data_type.py", HOST / "operad_data_type.py"),
        (OPERAD / "yaml" / "operad_data_type.yaml", HOST / "operad_data_type.yaml"),
    ):
        assert canonical.read_bytes() == host.read_bytes(), host
