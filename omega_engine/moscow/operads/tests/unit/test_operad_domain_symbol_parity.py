"""Symbol parity and module structure verification for omega_engine.moscow.operads.domain.operad.

Verifies that:
1. Each domain class is defined in its own dedicated single-class module.
2. Legacy module facades (colours, evidence, operad, operation, planar, treg) re-export identical symbols.
3. Package __init__ re-exports identical symbols via lazy/standard imports.

AuthorityEffect: None.
"""

from __future__ import annotations

import omega_engine.moscow.operads.domain.operad as pkg
from omega_engine.moscow.operads.domain.operad import (
    admitted_colours,
    agent_slice,
    checked_false_positive,
    colour,
    colour_signature,
    coloured_operad,
    colours,
    evidence,
    evidence_observation,
    evidence_receipt,
    evidence_type,
    operad,
    operad_treg_receipt,
    operad_treg_supervisor,
    operation,
    operation_signature,
    planar,
    planar_tree,
    tree_composition_witness,
    treg,
)


def test_operad_domain_classes_have_dedicated_files() -> None:
    """Each domain class must be declared in its dedicated file, not a multi-class bundle."""
    class_to_module = {
        colour.Colour: "omega_engine.moscow.operads.domain.operad.colour",
        colour_signature.ColourSignature: "omega_engine.moscow.operads.domain.operad.colour_signature",
        evidence_type.EvidenceType: "omega_engine.moscow.operads.domain.operad.evidence_type",
        evidence_observation.EvidenceObservation: "omega_engine.moscow.operads.domain.operad.evidence_observation",
        evidence_receipt.EvidenceReceipt: "omega_engine.moscow.operads.domain.operad.evidence_receipt",
        operation_signature.OperationSignature: "omega_engine.moscow.operads.domain.operad.operation_signature",
        agent_slice.AgentSlice: "omega_engine.moscow.operads.domain.operad.agent_slice",
        coloured_operad.ColouredOperad: "omega_engine.moscow.operads.domain.operad.coloured_operad",
        planar_tree.PlanarTree: "omega_engine.moscow.operads.domain.operad.planar_tree",
        tree_composition_witness.TreeCompositionWitness: "omega_engine.moscow.operads.domain.operad.tree_composition_witness",
        checked_false_positive.CheckedFalsePositive: "omega_engine.moscow.operads.domain.operad.checked_false_positive",
        operad_treg_receipt.OperadTregReceipt: "omega_engine.moscow.operads.domain.operad.operad_treg_receipt",
        operad_treg_supervisor.OperadTregSupervisor: "omega_engine.moscow.operads.domain.operad.operad_treg_supervisor",
    }

    for cls, expected_mod in class_to_module.items():
        assert cls.__module__ == expected_mod, f"Class {cls.__name__} defined in {cls.__module__}, expected {expected_mod}"


def test_legacy_modules_symbol_parity() -> None:
    """Legacy module files must re-export exact class identities."""
    # Colours
    assert colours.Colour is colour.Colour
    assert colours.ColourSignature is colour_signature.ColourSignature
    assert colours.ADMITTED_FINITE_COLOURS is admitted_colours.ADMITTED_FINITE_COLOURS

    # Evidence
    assert evidence.EvidenceType is evidence_type.EvidenceType
    assert evidence.EvidenceObservation is evidence_observation.EvidenceObservation
    assert evidence.EvidenceReceipt is evidence_receipt.EvidenceReceipt

    # Operation
    assert operation.OperationSignature is operation_signature.OperationSignature

    # Operad
    assert operad.AgentSlice is agent_slice.AgentSlice
    assert operad.ColouredOperad is coloured_operad.ColouredOperad

    # Planar
    assert planar.PlanarTree is planar_tree.PlanarTree
    assert planar.TreeCompositionWitness is tree_composition_witness.TreeCompositionWitness

    # Treg
    assert treg.CheckedFalsePositive is checked_false_positive.CheckedFalsePositive
    assert treg.OperadTregReceipt is operad_treg_receipt.OperadTregReceipt
    assert treg.OperadTregSupervisor is operad_treg_supervisor.OperadTregSupervisor


def test_package_init_symbol_parity() -> None:
    """Package __init__ must expose exact class identities."""
    assert pkg.Colour is colour.Colour
    assert pkg.ColourSignature is colour_signature.ColourSignature
    assert pkg.ADMITTED_FINITE_COLOURS is admitted_colours.ADMITTED_FINITE_COLOURS
    assert pkg.EvidenceType is evidence_type.EvidenceType
    assert pkg.EvidenceObservation is evidence_observation.EvidenceObservation
    assert pkg.EvidenceReceipt is evidence_receipt.EvidenceReceipt
    assert pkg.OperationSignature is operation_signature.OperationSignature
    assert pkg.AgentSlice is agent_slice.AgentSlice
    assert pkg.ColouredOperad is coloured_operad.ColouredOperad
    assert pkg.PlanarTree is planar_tree.PlanarTree
    assert pkg.TreeCompositionWitness is tree_composition_witness.TreeCompositionWitness
    assert pkg.CheckedFalsePositive is checked_false_positive.CheckedFalsePositive
    assert pkg.OperadTregReceipt is operad_treg_receipt.OperadTregReceipt
    assert pkg.OperadTregSupervisor is operad_treg_supervisor.OperadTregSupervisor
