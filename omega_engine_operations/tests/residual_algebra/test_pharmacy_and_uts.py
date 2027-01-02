"""
test_pharmacy_and_uts.py
========================

Unit and integration tests for UnifiedOETraceStore and PharmacySeeder.
AuthorityEffect: None.
"""

import json
import pytest

from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import (
    Antibody,
    PharmacySeeder,
)
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_byte_writer,
    filesystem_catalog_bytes,
)
from omega_engine.moscow.symbol_game.domain.bridge.unified_oe_trace import (
    UnifiedOETraceStore,
)
from omega_engine.moscow.symbol_game.infrastructure.persistence.run_artifact_sink import (
    FilesystemRunArtifactSink,
)
from omega_engine.moscow.symbol_game.controllers.symbol_game_controller import (
    SymbolGameController,
)


def test_unified_oe_trace_store_append_and_read(tmp_path):
    """Verify append-only master log stream functionality."""
    store = UnifiedOETraceStore(FilesystemRunArtifactSink(tmp_path))

    rec1 = store.append_trace(
        task_id="test_run_1",
        initial_input="Verify Stokes exact coboundary theorem",
        terminal_status="PASS_TO_MASTER",
        rounds_completed=4,
        final_phi1=0.0,
        final_gamma2=0.0,
        final_active_count=0,
        evidence_sha256="abc12345" * 8,
    )

    assert rec1.task_id == "test_run_1"
    assert rec1.verdict["verdict"] == "CRYSTALLIZED"
    assert rec1.residuals["is_exact"]

    # Append second record
    rec2 = store.append_trace(
        task_id="test_run_2",
        initial_input="Refactor circular dependency in module",
        terminal_status="CHILD_PACKET",
        rounds_completed=2,
        final_phi1=1.5,
        final_gamma2=0.0,
        final_active_count=1,
        failure_modes=["circular_import:mod_a<->mod_b"],
        antibodies_mined=["ab_circular_import_12345678"],
        evidence_sha256="def12345" * 8,
    )

    assert rec2.verdict["verdict"] == "COMPOSTED"
    assert not rec2.residuals["is_exact"]

    # Read all traces
    all_traces = store.read_all_traces()
    assert len(all_traces) == 2
    assert all_traces[0]["task_id"] == "test_run_1"
    assert all_traces[1]["task_id"] == "test_run_2"
    assert all_traces[1]["antibodies_mined"] == ["ab_circular_import_12345678"]


def test_pharmacy_seeder_antibody_mining(tmp_path):
    """Verify deterministic mining of defect antibodies and catalog creation."""
    seeder = PharmacySeeder(tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes)

    defects = [
        "defect:clean_arch_violation:domain.order->infrastructure.db",
        "defect:circular_import:domain.order<->infrastructure.db",
        "defect:syntax_error:domain.broken",
    ]

    farmed = seeder.farm_antibodies_from_defects(
        defects,
        run_id="test_mining_run_01",
        task_id="test_ast_refactor",
    )

    assert len(farmed) == 3
    assert all(isinstance(ab, Antibody) for ab in farmed)
    assert all(ab.pharmacy_status == "candidate" for ab in farmed)
    assert all(ab.authority_effect == "None" for ab in farmed)

    # Check individual antibody files exist on disk
    for ab in farmed:
        ab_file = tmp_path / "_intelligence" / "antibodies" / f"{ab.antibody_id}.json"
        assert ab_file.exists()
        with open(ab_file, "r", encoding="utf-8") as f:
            data = json.load(f)
            assert data["antibody_id"] == ab.antibody_id
            assert data["failure_class"] == ab.failure_class

    # Check catalog aggregation
    cat = seeder.load_catalog()
    assert "antibodies" in cat
    assert len(cat["antibodies"]) == 3
    assert cat["last_mined_run_id"] == "test_mining_run_01"


def test_symbol_game_automatic_uts_and_antibody_farming(tmp_path):
    """Verify that running Symbol Game legacy specimen refuses without Rust functional adapter."""
    from omega_engine.moscow.symbol_game.functional_boundary import RustFunctionalRequired
    controller = SymbolGameController(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired):
        controller.run_live_ast_refactoring_specimen()
