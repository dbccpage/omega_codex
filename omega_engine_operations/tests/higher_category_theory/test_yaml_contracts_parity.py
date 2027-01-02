"""Contract document checks, not operational schema or semantic certification. AuthorityEffect: None."""
from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest
import yaml

from omega_engine.moscow.govt.contracts.contract_corpus import validate_contract_corpus

ROOT = Path(__file__).resolve().parents[3]
CONTRACTS = ROOT / "omega_engine/moscow/govt/contracts/contracts_omega_engine_crates/mathematics/higher_category_theory"
LEAN_NAMES = (
    "bicategory", "two_category", "braided_monoidal_category", "ribbon_category",
    "higher_functor", "higher_natural_transformation",
)
UNIMPLEMENTED_NATIVE = set(LEAN_NAMES) - {"bicategory", "two_category"}


class UniqueKeyLoader(yaml.SafeLoader):
    def construct_mapping(self, node: yaml.MappingNode, deep: bool = False) -> dict:
        mapping = {}
        for key_node, value_node in node.value:
            key = self.construct_object(key_node, deep=deep)
            if key in mapping:
                raise ValueError(f"Duplicate YAML key: {key}")
            mapping[key] = self.construct_object(value_node, deep=deep)
        return mapping


def read_contract(name: str) -> dict[str, Any]:
    raw = (CONTRACTS / f"{name}.contract.yaml").read_bytes()
    assert not raw.startswith(b"\xef\xbb\xbf")
    data = yaml.load(raw.decode("utf-8"), Loader=UniqueKeyLoader)
    assert isinstance(data, dict)
    return data


def test_contract_corpus_is_parseable_but_not_operationally_validated() -> None:
    paths = sorted(CONTRACTS.glob("*.contract.yaml"))
    assert len(paths) == 22
    for path in paths:
        data = read_contract(path.name.removesuffix(".contract.yaml"))
        assert data["schema_version"] == "omega.contract.v1"
        assert re.fullmatch(r"urn:omega:math:[a-z0-9_-]+:v\d+\.\d+\.\d+", data["contract_id"])
    report = validate_contract_corpus(CONTRACTS)
    assert not [issue for issue in report.issues if issue.severity == "error"]
    assert len(report.dispositions) == 22
    assert {item.disposition for item in report.dispositions} == {"RECOGNIZED_UNVALIDATED"}


@pytest.mark.parametrize("name", LEAN_NAMES)
def test_new_lean_contracts_retain_evidence_ceiling(name: str) -> None:
    data = read_contract(name)
    assert data["status"] == "mathematical_wip"
    desc = data["descriptor"]
    assert desc["evidence_ceiling"] == "ShapeOnly"
    assert desc["authority_effect"] == "none"
    assert desc["runtime_enforcement"] is False
    assert desc["customer_claim_allowed"] is False
    assert data["lean_binding"]["scope"] == "algebraic_structure_with_law_fields"
    if name in UNIMPLEMENTED_NATIVE:
        assert "rust_binding" not in data
    else:
        assert data["rust_binding"]["scope"] == "finite_table_diagnostics_only"
        assert data["rust_binding"]["complete_contract_implementation"] is False


def test_duplicate_yaml_keys_are_rejected() -> None:
    with pytest.raises(ValueError, match="Duplicate YAML key"):
        yaml.load("contract_id: first\ncontract_id: second\n", Loader=UniqueKeyLoader)
