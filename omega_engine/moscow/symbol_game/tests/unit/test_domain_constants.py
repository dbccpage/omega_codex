"""Unit tests for Shared Kernel domain constants and YAML parity."""

from __future__ import annotations

from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_pfp.domain.shared_kernel.domain_constants import (
    AUTHORITY_EFFECT_NONE,
    DEFAULT_DOMAIN_CONSTANTS,
    DEFAULT_POLICY_ID,
    PATTERN_SHA256_HEX,
    AuthorityEffectConstant,
    CommonKeyConstant,
    DomainConstants,
    ExtensionKindConstant,
    PolicyIdentifierConstant,
    RegexPatternConstant,
    TerminalStatusConstant,
    VerificationOutcomeConstant,
)
from omega_engine_pfp.domain.shared_kernel.yaml_strict import strict_yaml_load


def test_domain_constants_model_defaults() -> None:
    constants = DomainConstants()
    assert constants.authority_effect == "None"
    assert constants.default_policy_id == "SPK-001"
    assert constants.status_pass == "PASS"
    assert constants.status_fail == "FAIL"
    assert constants.key_schema_version == "schema_version"
    assert constants.key_task_id == "task_id"


def test_domain_constants_immutability() -> None:
    constants = DomainConstants()
    with pytest.raises(ValidationError):
        constants.status_pass = "CHANGED"  # type: ignore[misc]


def test_yaml_parity() -> None:
    yaml_path = (
        Path(__file__).resolve().parents[2]
        / "domain"
        / "shared_kernel"
        / "domain_constants.yaml"
    )
    assert yaml_path.exists(), f"Missing {yaml_path}"
    data = strict_yaml_load(yaml_path.read_text(encoding="utf-8"))

    assert data["authority_effect"] == AUTHORITY_EFFECT_NONE
    assert data["default_policy_id"] == DEFAULT_POLICY_ID
    assert data["patterns"]["sha256_hex"] == PATTERN_SHA256_HEX
    assert data["terminal_statuses"]["pass"] == TerminalStatusConstant.PASS.value
    assert data["common_keys"]["schema_version"] == CommonKeyConstant.SCHEMA_VERSION.value
    assert data["extension_kinds"]["markdown"] == ExtensionKindConstant.MARKDOWN.value


def test_direct_constants_match_enums() -> None:
    assert AUTHORITY_EFFECT_NONE == AuthorityEffectConstant.NONE.value
    assert DEFAULT_POLICY_ID == PolicyIdentifierConstant.DEFAULT_POLICY_ID.value
    assert PATTERN_SHA256_HEX == RegexPatternConstant.SHA256_HEX.value
    assert DEFAULT_DOMAIN_CONSTANTS.outcome_rederived == VerificationOutcomeConstant.REDERIVED.value
