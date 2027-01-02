"""test_composition_root.py — Unit tests for Clean Architecture Composition Root.

AuthorityEffect: None.
Verifies that:
1. Composition root correctly instantiates all infrastructure adapters and repositories.
2. Presentation controllers can be constructed with pure dependency injection.
3. Controllers can be instantiated with default adapters via composition root factories.
"""

from __future__ import annotations

from pathlib import Path
import pytest

from omega_engine_pfp.entrypoints.composition_root import (
    build_airy_problem,
    build_coda_problem,
    build_narrative_emitter,
    build_pfp_controller,
    build_symbol_game_controller,
    build_symbol_game_engine,
    build_turn_driver_controller,
    create_default_demo_runner,
    create_default_event_bus,
    create_default_gate_evaluator,
    create_default_outbox,
    create_default_pfp_provider,
    create_default_pfp_solver,
    create_default_pfp_storage,
    create_default_pipeline_runner,
    create_file_turn_driver_journal,
)
from omega_engine_pfp.controllers.pfp_controller import PfpController
from omega_engine_pfp.controllers.symbol_game_controller import SymbolGameController
from omega_engine_pfp.controllers.symbol_game_engine import SymbolGameEngine
from omega_engine_pfp.controllers.turn_driver_controller import TurnDriverController
from omega_engine_pfp.domain.entities.turn_driver_state import (
    EngineTurnStateV1,
    PromptPolicyV1,
)


def test_infrastructure_adapter_factories(tmp_path: Path) -> None:
    """Verify all infrastructure factories instantiate valid port implementations."""
    storage = create_default_pfp_storage()
    assert hasattr(storage, "load_stage_controller")
    assert hasattr(storage, "load_schema_catalog")

    provider = create_default_pfp_provider()
    assert hasattr(provider, "generate_candidate")

    gate_eval = create_default_gate_evaluator()
    assert hasattr(gate_eval, "evaluate_gate")
    assert hasattr(gate_eval, "evaluate_tribunal")

    solver = create_default_pfp_solver()
    assert hasattr(solver, "verify_nilpotency")
    assert hasattr(solver, "compute_gamma2")

    demo_runner = create_default_demo_runner()
    assert hasattr(demo_runner, "run_demo")

    pipeline_runner = create_default_pipeline_runner()
    assert pipeline_runner is not None

    event_bus = create_default_event_bus()
    assert hasattr(event_bus, "publish")
    assert hasattr(event_bus, "subscribe")

    outbox = create_default_outbox(event_bus)
    assert hasattr(outbox, "stage_event")
    assert hasattr(outbox, "dispatch_pending")

    journal = create_file_turn_driver_journal(tmp_path / "traces")
    assert hasattr(journal, "record_step")
    assert hasattr(journal, "ddc_trace_path")


def test_build_narrative_emitter(tmp_path: Path) -> None:
    """Verify composition root correctly constructs narrative emitter with filesystem sink."""
    emitter = build_narrative_emitter(tmp_path / "intel")
    assert emitter is not None
    assert hasattr(emitter, "emit_full_trace")


def test_build_pfp_controller_default_and_injected() -> None:
    """Verify PfpController composition root builder with defaults and custom injections."""
    ctrl_default = build_pfp_controller()
    assert isinstance(ctrl_default, PfpController)
    assert hasattr(ctrl_default.storage, "load_stage_controller")
    assert hasattr(ctrl_default.provider, "generate_candidate")

    # Injected custom ports
    custom_storage = create_default_pfp_storage()
    custom_provider = create_default_pfp_provider()
    ctrl_injected = build_pfp_controller(
        storage=custom_storage,
        provider=custom_provider,
    )
    assert ctrl_injected.storage is custom_storage
    assert ctrl_injected.provider is custom_provider


def test_build_symbol_game_controller(tmp_path: Path) -> None:
    """Verify SymbolGameController composition root builder."""
    ctrl = build_symbol_game_controller(target_dir=tmp_path)
    assert isinstance(ctrl, SymbolGameController)
    assert ctrl.use_case is not None


def test_build_symbol_game_engine(tmp_path: Path) -> None:
    """Verify SymbolGameEngine composition root builder."""
    engine = build_symbol_game_engine(target_dir=tmp_path)
    assert isinstance(engine, SymbolGameEngine)
    assert hasattr(engine.event_bus, "publish")
    assert hasattr(engine.outbox, "stage_event")


def test_build_turn_driver_controller(tmp_path: Path) -> None:
    """Verify TurnDriverController composition root builder."""
    state = EngineTurnStateV1(
        round_seq=1,
        specification_digest="spec_test",
        current_phi1=0,
        current_gamma2=0,
        open_defect_count=0,
    )
    policy = PromptPolicyV1(
        regime_id="a" * 64,
        regime_kind="SYMBOL_GAME_ROUND",
        admitted_constructors=["repair_edge"],
        kill_conditions=["budget_exhausted"],
        required_reply_fields=["candidate_id", "proposed_diff"],
        max_tokens=2048,
    )
    ctrl = build_turn_driver_controller(
        trace_dir=tmp_path / "traces",
        state=state,
        policy=policy,
    )
    assert isinstance(ctrl, TurnDriverController)
    assert hasattr(ctrl.journal, "record_step")


def test_problem_builder_shortcuts() -> None:
    """Verify problem builder shortcuts delegate properly."""
    assert callable(build_airy_problem)
    assert callable(build_coda_problem)
