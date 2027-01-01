"""Verification suite for Agent Meekers, Ooutwire Directorates, and Operation Pokrov."""

import os

import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    BUREAUS_SUBPATH,
    DIRECTORATES_SUBPATH,
)
from omega_engine_cognitive_operations.use_cases.cognitive_warfare.operation_pokrov_emitter import (
    ROOT_DIR,
    emit_operation_pokrov_dossier,
)

DIRECTORATES_DIR = os.path.join(ROOT_DIR, *DIRECTORATES_SUBPATH.parts)
BUREAUS_DIR = os.path.join(ROOT_DIR, *BUREAUS_SUBPATH.parts)


def test_directorate_yaml_integrity():
    """Verifies underlying directorate and bureau YAML files."""
    # Check Directorates YAML
    for d_file in ["01_directorate_epistemological.yaml", "02_directorate_circus.yaml"]:
        d_path = os.path.join(DIRECTORATES_DIR, d_file)
        assert os.path.exists(d_path), f"Directorate {d_file} must exist"
        with open(d_path, "r", encoding="utf-8") as f:
            data = yaml.safe_load(f)
        assert len(data.get("operatives", [])) >= 8

    # Check Bureaus YAML
    for b_file in [
        "01_bureau_interrogation_and_infiltration.yaml",
        "02_bureau_lamplighters_surveillance.yaml",
        "03_bureau_dialectical_gauge_breaks.yaml",
        "04_bureau_mole_hunting.yaml",
    ]:
        b_path = os.path.join(BUREAUS_DIR, b_file)
        assert os.path.exists(b_path), f"Bureau {b_file} must exist"
        with open(b_path, "r", encoding="utf-8") as f:
            data = yaml.safe_load(f)
        assert len(data.get("protocols", [])) >= 3


def test_operation_pokrov_emission_dossier_format():
    """Verifies that Operation Pokrov dossiers format strictly under Doc 0: Project Indigo."""
    test_uuid = "test-uuid-pokrov-001"
    emitted_path = emit_operation_pokrov_dossier(
        target_context="omega_engine_pfp/crates/register_machine",
        triggering_vector="cognitive_exploits:argument_exploit_patterns:5",
        lead_bureau="bureau_interrogation_and_infiltration",
        lead_operative="socrates",
        interrogation_findings="- Socrates asked 3 elenctic questions unmasking an unhandled out-of-bounds register index.",
        counter_intelligence_assessment="- Zero fifth-column collusion found; pure architectural blindspot.",
        operational_directives="- Lamplighters to maintain passive wiretap on register machine refactor.",
        dossier_id=test_uuid,
    )

    try:
        assert os.path.exists(emitted_path)
        with open(emitted_path, "r", encoding="utf-8") as f:
            content = f.read()

        # Check Doc 0: Project Indigo: Team Yooper: v0 compliance
        assert "# INTERNAL // PROGRAM INDIGO // TEAM YOOPER: V0" in content
        assert "TOP SECRET" not in content and "SCI" not in content.replace("SCIENCE", "")
        assert (
            "## OPERATION POKROV: CLASSIFIED INTELLIGENCE DOSSIER" in content
        )
        assert f"`{test_uuid}`" in content
        assert "EYES ONLY: MEEKERS, OOUTWIRE, SADC-BLACKROD" in content
        assert "### 1. Executive Intelligence Summary" in content
        assert "### 2. Dialectical & Interrogative Findings" in content
        assert "### 3. Counter-Intelligence & Fifth-Column Assessment" in content
        assert "### 4. Operational Directives & Passive Monitoring" in content
    finally:
        if os.path.exists(emitted_path):
            os.remove(emitted_path)
