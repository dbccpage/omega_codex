"""test_retinue_22_cast_totality.py
==================================

Verification test suite for the complete 22-character Woland Retinue cast,
their deterministic operator packages, and parity with on-disk primary gates.

Governing Epic: EPIC-OE-WOLAND-001
AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import re
import sys
from typing import Any, Dict

import pytest
import yaml

from omega_engine_woland.domain.residual_algebra.character_operators import (
    CharacterOperatorRegistry,
    _OPERATOR_SPECS,
)


def _find_repo_root() -> Path:
    current = Path(__file__).resolve().parent
    for parent in [current] + list(current.parents):
        if (parent / ".git").is_dir() or (parent / "omega_engine_woland").is_dir():
            return parent
    return current.parents[2]


REPO_ROOT = _find_repo_root()
_PRIMARY_GATES_DIR = REPO_ROOT / "omega_engine_woland" / "the_master_and_margarita" / "gates"
_LEGACY_GATES_DIR = REPO_ROOT / "omega_engine_governance" / "the_master_and_margarita" / "gates"
GATES_DIR = _PRIMARY_GATES_DIR if _PRIMARY_GATES_DIR.exists() else _LEGACY_GATES_DIR

FORBIDDEN_WORDS = [
    "proves", "guarantees", "mathematically verifies", "fundamentally",
    "true intelligence", "impossible", "universal", "flawless",
    "perfectly", "clearly", "obviously", "simply", "merely", "weaponized"
]


def test_twenty_two_operator_specs_registered() -> None:
    """Validate that exactly 22 character operator specifications are registered."""
    specs = CharacterOperatorRegistry.registered_specs()
    assert len(specs) == 22, f"Expected exactly 22 registered specs, found {len(specs)}"

    keys = [spec.key for spec in specs]
    assert len(keys) == len(set(keys)), "Operator spec keys must be strictly unique"

    for spec in specs:
        assert len(spec.aliases) > 0, f"Operator {spec.key} must declare at least one alias"
        assert len(spec.nonclaim.strip()) > 0, f"Operator {spec.key} must have non-empty nonclaim"
        assert len(spec.witness_data) > 0, f"Operator {spec.key} must provide witness data"


def test_claim_hygiene_across_all_operator_nonclaims() -> None:
    """Verify that zero promotional certainty markers or forbidden verbs exist in nonclaims."""
    specs = CharacterOperatorRegistry.registered_specs()
    violations = []
    for spec in specs:
        for word in FORBIDDEN_WORDS:
            if re.search(r"\b" + re.escape(word) + r"\b", spec.nonclaim, re.IGNORECASE):
                violations.append((spec.key, word, spec.nonclaim))

    assert not violations, f"Claim hygiene violations detected in operator nonclaims: {violations}"


@pytest.mark.parametrize(
    "character_name,expected_witness_prefix",
    [
        ("hella", "hella_cold_syntax"),
        ("koroviev", "koroviev_checked_jacket"),
        ("begemot", "begemot_gs001"),
        ("azazello", "azazello_fanged"),
        ("abadonna", "abadonna_zero_backdoor"),
        ("margarita", "margarita_queen_of_ball"),
        ("master", "master_manuscripts"),
        ("bezdomny", "prediction_error_assimilated"),
        ("bengalsky", "bengalsky_unearned_claims"),
        ("annushka", "annushka_sunflower_oil"),
        ("stravinsky", "stravinsky_two_ivans"),
        ("pilate", "pilate_governance_cowardice"),
        ("woland", "woland_adversarial_terminal"),
        ("natasha", "natasha_witch_flight"),
        ("jeremy", "jeremy_yankee_solver"),
        ("liudmila", "liudmila_calm_problem"),
        ("polina", "polina_razor_sharp"),
        ("yaroslava", "yaroslava_punctual_discipline"),
        ("levy_matvei", "levy_matvei_unyielding"),
        ("aphranius", "aphranius_secret_guard"),
        ("yeshua", "yeshua_finite_truth"),
        ("ratslayer", "ratslayer_centurion_discipline"),
    ],
)
def test_all_twenty_two_characters_resolve_without_generic_fallback(
    character_name: str, expected_witness_prefix: str
) -> None:
    """Assert each of the 22 characters resolves to its distinct typed package."""
    pkg = CharacterOperatorRegistry.get_operator_package(character_name)
    assert not pkg.nonclaim.startswith("Generic diagnostic operator"), (
        f"Character '{character_name}' fell back to generic fallback package"
    )

    initial_carrier: Dict[str, Any] = {"initialized": True}
    transformed = pkg.pure_transform(initial_carrier)
    assert transformed != initial_carrier, f"Transform for {character_name} must modify carrier"

    cochain = pkg.observation_maps(initial_carrier, transformed)
    assert cochain.residual_sort == pkg.residual_out
    assert len(cochain.witness_data) > 0
    assert any(
        expected_witness_prefix in str(w) for w in cochain.witness_data
    ), f"Witness mismatch for {character_name}: {cochain.witness_data}"


def test_twenty_two_primary_gates_yaml_parity() -> None:
    """Verify on-disk gate YAML files in the locus parse and align with the 22 characters."""
    assert GATES_DIR.is_dir(), f"Gates directory not found at: {GATES_DIR}"

    spec = importlib.util.spec_from_file_location("pfp_gate_types", GATES_DIR / "gate_types.py")
    assert spec is not None and spec.loader is not None
    gt = importlib.util.module_from_spec(spec)
    sys.modules["pfp_gate_types"] = gt
    spec.loader.exec_module(gt)

    raw_register = yaml.safe_load((GATES_DIR / "gate_register.yaml").read_text(encoding="utf-8"))
    register = gt.GateRegister.model_validate(raw_register, strict=False)

    assert len(register.primary_gates) == 22, f"Expected 22 primary gates, got {len(register.primary_gates)}"
    assert len(register.intergates) == 10, f"Expected 10 intergates, got {len(register.intergates)}"
    assert len(register.empirical_gates) == 3, f"Expected 3 empirical gates, got {len(register.empirical_gates)}"

    # Confirm every primary gate character resolves in CharacterOperatorRegistry
    for gate in register.primary_gates:
        pkg = CharacterOperatorRegistry.get_operator_package(gate.character.lower())
        assert not pkg.nonclaim.startswith("Generic diagnostic operator"), (
            f"Gate '{gate.gate_id}' ({gate.name}) character '{gate.character}' failed to resolve to a typed package"
        )
