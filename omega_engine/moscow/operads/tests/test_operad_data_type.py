"""Tests for Operad Data Types and JSON artifact integrity.

AuthorityEffect: None.

Validates that all operad files under `.agents/skill_operads/` parse cleanly
into their corresponding Pydantic models, match the declared YAML schema,
and respect all structural invariants.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
import pytest
import yaml

_REPO_ROOT = Path(__file__).resolve().parents[4]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from omega_engine.moscow.operads.skill_operad.operad_data_type import (
    AgentCapabilitySlice,
    AgentCapabilitySlicesManifest,
    CapabilityCatalog,
    CatalogAgent,
    CatalogSkill,
    Composition,
    CompositionMatrix,
    EpisodeSinkBaseline,
    EpisodeSinkEntry,
    EvidenceTraceEntry,
    OperadColour,
    OperadOperation,
    OperadSignature,
    Operand,
    OperandRegistry,
    SynthesizedMetaSkill,
    load_operad_file,
)

OPERAD_DIR = _REPO_ROOT / ".agents/skill_operads"
YAML_SCHEMA_PATH = OPERAD_DIR / "operad_data_type.yaml"


def test_operad_signature_validates() -> None:
    path = OPERAD_DIR / "operad_signature.json"
    doc = load_operad_file(path)
    assert isinstance(doc, OperadSignature)
    assert len(doc.colours) == 10
    assert len(doc.identities) == 10
    assert len(doc.operations) >= 1
    cat = load_operad_file(OPERAD_DIR / "capability_catalog.v1.json")
    assert isinstance(cat, CapabilityCatalog)
    assert len(doc.operations) == len(cat.skills)

    # Verify canonical colours
    admitted_colours = {c.value for c in OperadColour}
    assert set(doc.colours.keys()) == admitted_colours

    # Verify identity operations
    for ident in doc.identities:
        assert ident.arity == 1
        assert ident.equivariant is True
        assert ident.source_colours[0] == ident.target_colour
        assert ident.target_colour in admitted_colours

    # Verify operations
    for op in doc.operations:
        assert op.arity == len(op.source_colours)
        assert op.target_colour in admitted_colours
        for sc in op.source_colours:
            assert sc in admitted_colours


def test_composition_matrix_validates() -> None:
    path = OPERAD_DIR / "composition_matrix.json"
    doc = load_operad_file(path)
    assert isinstance(doc, CompositionMatrix)
    assert isinstance(doc.compositions, list)
    assert len(doc.synthesized_meta_skills) >= 1

    meta_skill = doc.synthesized_meta_skills[0]
    assert len(meta_skill.source_colours) >= 1
    assert meta_skill.target_colour in {c.value for c in OperadColour}


def test_agent_capability_slices_validates() -> None:
    path = OPERAD_DIR / "agent_capability_slices.json"
    doc = load_operad_file(path)
    assert isinstance(doc, AgentCapabilitySlicesManifest)
    assert len(doc.agents) == 12

    for agent_id, slice_info in doc.agents.items():
        assert len(slice_info.sub_operad) > 0
        assert len(slice_info.licensed_skills) >= 0


def test_operand_registry_validates() -> None:
    path = OPERAD_DIR / "operand_registry.json"
    doc = load_operad_file(path)
    assert isinstance(doc, OperandRegistry)
    assert doc.authority_effect == "None"
    assert len(doc.operands) >= 4

    for operand in doc.operands:
        assert operand.operand_id.startswith("op_")
        assert len(operand.title) > 0
        assert len(operand.text) > 0


def test_episode_sink_baseline_validates() -> None:
    path = OPERAD_DIR / "episode_sink_baseline.json"
    doc = load_operad_file(path)
    assert isinstance(doc, EpisodeSinkBaseline)
    assert doc.authority_effect == "None"
    assert len(doc.entries) >= 20

    for entry in doc.entries:
        assert entry.day.endswith(".jsonl")
        assert len(entry.id) > 0


def test_evidence_trace_validates() -> None:
    path = OPERAD_DIR / "evidence_trace.json"
    doc = load_operad_file(path)
    assert isinstance(doc, list)
    assert len(doc) >= 5

    for entry in doc:
        assert isinstance(entry, EvidenceTraceEntry)
        assert entry.phi_before >= 0
        assert entry.phi_after >= 0


def test_capability_catalog_validates() -> None:
    path = OPERAD_DIR / "capability_catalog.v1.json"
    doc = load_operad_file(path)
    assert isinstance(doc, CapabilityCatalog)
    assert doc.authority_effect == "none"
    sig = load_operad_file(OPERAD_DIR / "operad_signature.json")
    assert isinstance(sig, OperadSignature)
    assert len(doc.skills) >= 1
    assert len(doc.skills) == len(sig.operations)
    assert len(doc.agents) == 12
    assert len(doc.catalog_digest) > 0


def test_yaml_schema_concordance() -> None:
    assert YAML_SCHEMA_PATH.is_file()
    schema = yaml.safe_load(YAML_SCHEMA_PATH.read_text(encoding="utf-8"))
    assert schema["$id"] == "omega.oewas.operad_data_type.v1"
    assert "OperadSignature" in schema["$defs"]
    assert "CompositionMatrix" in schema["$defs"]
    assert "OperandRegistry" in schema["$defs"]
    assert "AgentCapabilitySlicesManifest" in schema["$defs"]
    assert "EpisodeSinkBaseline" in schema["$defs"]
    assert "CapabilityCatalog" in schema["$defs"]
