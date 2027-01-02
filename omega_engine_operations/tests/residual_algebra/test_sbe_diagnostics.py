"""
test_sbe_diagnostics.py
=======================

Unit and integration tests for Symmetry Breaking Engine (SBE)
quantum density and von Neumann entropy diagnostics.
AuthorityEffect: None.
"""

import math
from pathlib import Path
import pytest

from omega_engine.moscow.symbol_game.domain.bridge.sbe import (
    SBE_DIMENSION,
    SBEAnalyzer,
    SBEDensityReport,
)
from omega_engine.moscow.symbol_game.domain.bridge.unified_oe_trace import (
    UnifiedOETraceStore,
)
from omega_engine.moscow.symbol_game.controllers.symbol_game_controller import (
    SymbolGameController,
)


def test_sbe_text_to_state_vector():
    """Verify that arbitrary UTF-8 text compiles to a normalized state in C^28."""
    analyzer = SBEAnalyzer()
    psi = analyzer.text_to_state_vector("Every finite text problem transforms into a cochain")

    assert len(psi) == SBE_DIMENSION
    assert math.isclose(float(sum(abs(x) ** 2 for x in psi)), 1.0, rel_tol=1e-6)


def test_sbe_pure_state_analysis():
    """Verify pure state projector rho = |psi><psi| properties (purity=1, entropy=0)."""
    analyzer = SBEAnalyzer()
    rep = analyzer.analyze_text("Strict verified descent under Stokes exact coboundary.")

    assert isinstance(rep, SBEDensityReport)
    assert rep.dim == SBE_DIMENSION
    assert math.isclose(rep.purity, 1.0, rel_tol=1e-5)
    assert math.isclose(rep.entropy_bits, 0.0, abs_tol=1e-4)
    assert rep.nonzero_eigenvalues == 1
    assert math.isclose(rep.top_eigenvalue, 1.0, rel_tol=1e-5)
    assert rep.authority_effect == "None"


def test_sbe_dialogue_ensemble_mixture():
    """Verify multi-turn dialogue mixture rho = sum w_i |psi_i><psi_i| produces mixed density."""
    analyzer = SBEAnalyzer()
    turns = [
        "Jeremy: Look at this proposal for step 1.",
        "Koroviev: Host projection reveals Phi_1=3.5 across active defects!",
        "Polina: Stop arguing with fancy equations and fix the broken constraints!",
        "Liudmila: Stop the panic, look at the descent metric step by step.",
        "Yaroslava: Checklist for step 1 bound and verified.",
        "Yeshua: The residual mass is a finite misalignment.",
        "Woland: Emit child packet and continue the reduction.",
    ]

    rep = analyzer.analyze_dialogue_ensemble(turns)

    assert isinstance(rep, SBEDensityReport)
    assert rep.dim == SBE_DIMENSION
    # Mixed state has purity < 1.0 and entropy > 0.0
    assert 0.0 < rep.purity < 1.0
    assert rep.entropy_bits > 0.0
    assert rep.nonzero_eigenvalues > 1
    assert rep.l1_coherence > 0.0


def test_sbe_end_to_end_in_symbol_game_and_uts(tmp_path):
    """Verify Symbol Game legacy specimen refuses without Rust functional adapter."""
    from omega_engine.moscow.symbol_game.functional_boundary import RustFunctionalRequired
    controller = SymbolGameController(target_dir=tmp_path)
    with pytest.raises(RustFunctionalRequired):
        controller.run_live_ast_refactoring_specimen()

