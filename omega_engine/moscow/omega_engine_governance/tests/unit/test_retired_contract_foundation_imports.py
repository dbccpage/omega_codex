"""Executable retirement edges, independent of actor-licensing controls."""

import pytest

from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.filesystem import (
    audit_contract_import_boundary,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.scanner import (
    scan_forbidden_contract_imports,
)


@pytest.mark.parametrize(
    "module",
    (
        "omega_engine.crates.contract_core.kinds",
        "omega_engine.crates.contract_core.schema",
        "omega_engine.crates.contract_core.sealed",
        "omega_engine.crates.contract_core.validate",
        "omega_engine.crates.type.evidence",
    ),
)
@pytest.mark.parametrize(
    "template,code",
    [
        ("import {module} as old\n", "FORBIDDEN_IMPORT"),
        ("from {module} import Thing\n", "FORBIDDEN_FROM_IMPORT"),
        (
            'import importlib as loader\nloader.import_module("{module}")\n',
            "FORBIDDEN_DYNAMIC_IMPORT",
        ),
        (
            'from importlib import import_module as load\nload("{module}")\n',
            "FORBIDDEN_DYNAMIC_IMPORT",
        ),
        ('__import__("{module}")\n', "FORBIDDEN_DYNAMIC_IMPORT"),
        (
            'import sys as runtime\nruntime.modules["{module}"] = object()\n',
            "FORBIDDEN_SYS_MODULES_ALIAS",
        ),
    ],
)
def test_retired_modules_reject_executable_edges(module, template, code):
    findings = scan_forbidden_contract_imports(template.format(module=module))
    assert any(item.code == code and item.target == module for item in findings)
    assert all(item.authority_effect is None for item in findings)


@pytest.mark.parametrize(
    "source,path,target",
    [
        (
            "from .schema import ContractDescriptor\n",
            "omega_engine/crates/contract_core/consumer.py",
            "omega_engine.crates.contract_core.schema",
        ),
        (
            "from .. import schema\n",
            "omega_engine/crates/contract_core/registry/__init__.py",
            "omega_engine.crates.contract_core.schema",
        ),
        (
            "from ...type import evidence\n",
            "omega_engine/crates/contract_core/registry/consumer.py",
            "omega_engine.crates.type.evidence",
        ),
        (
            "from omega_engine.crates.contract_core import ContractDescriptor\n",
            "consumer.py",
            "omega_engine.crates.contract_core.ContractDescriptor",
        ),
        (
            "from omega_engine.crates.type import EvidenceCeiling\n",
            "consumer.py",
            "omega_engine.crates.type.EvidenceCeiling",
        ),
    ],
)
def test_relative_and_parent_package_imports_cannot_hide_retired_edges(source, path, target):
    findings = scan_forbidden_contract_imports(source, source_path=path)
    assert any(item.code == "FORBIDDEN_FROM_IMPORT" and item.target == target for item in findings)


def test_canonical_imports_real_remaining_tools_and_historical_text_are_not_retired():
    source = """
from omega_engine_governance.contracts.schema import ContractDescriptor
from omega_engine_governance.contracts.evidence import EvidenceCeiling
from omega_engine.crates.contract_core.registry import v1_loader
from omega_engine.crates.type import EngineInput
history = "from omega_engine.crates.contract_core.schema import ContractDescriptor"
"""
    assert scan_forbidden_contract_imports(source) == ()


def test_audit_names_a_seeded_retired_edge_instead_of_claiming_an_empty_pass(tmp_path):
    consumer = tmp_path / "consumer.py"
    consumer.write_text(
        "from omega_engine_governance.contracts import SchemaHash\n", encoding="utf-8"
    )
    positive = audit_contract_import_boundary(tmp_path)
    assert positive.scanned_files == 1 and positive.is_clean
    consumer.write_text(
        "from omega_engine.crates.contract_core import SchemaHash\n", encoding="utf-8"
    )
    negative = audit_contract_import_boundary(tmp_path)
    assert negative.scanned_files == 1 and not negative.is_clean
    assert [(item.code, item.target) for item in negative.violations] == [
        ("FORBIDDEN_FROM_IMPORT", "omega_engine.crates.contract_core.SchemaHash"),
    ]


def test_zero_source_scope_is_a_refusal(tmp_path):
    result = audit_contract_import_boundary(tmp_path)
    assert result.scanned_files == 0 and not result.is_clean
    assert [item.code for item in result.violations] == ["EMPTY_IMPORT_BOUNDARY_SCOPE"]
