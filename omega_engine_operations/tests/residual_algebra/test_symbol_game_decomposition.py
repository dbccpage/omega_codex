from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
import numpy as np

from omega_engine.moscow.symbol_game.domain.ast_cochain.ast_source_parser import PythonSourceParser
from omega_engine.moscow.symbol_game.domain.ast_cochain.ast_dependency_complex import DependencyComplexBuilder
from omega_engine.moscow.symbol_game.infrastructure.adapters.rust_pfp_math import RustPfpMathAdapter
from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import PharmacySeeder
from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
    filesystem_byte_writer,
    filesystem_catalog_bytes,
)
from omega_engine_epistemic_immune_system.domain.pharmacy_templates import ANTIBODY_TEMPLATES as CANONICAL_ANTIBODY_TEMPLATES
from omega_engine.moscow.symbol_game.domain.bridge.sbe import TextStateProjector
from omega_engine.moscow.symbol_game.domain.bridge.trace_policy import PromptPerceptionClassifier, TraceVerdictPolicy
from omega_engine.moscow.symbol_game.domain.bridge.symbol_game_packets import SymbolGamePacketCompiler
from omega_engine.moscow.symbol_game.domain.models import ObstructionScore


def test_ast_parser_and_dependency_defects():
    sources = {
        "domain.order": "import infrastructure.db\nclass Order: pass\n",
        "infrastructure.db": "import domain.order\nclass Db: pass\n",
    }
    parsed = PythonSourceParser().parse(sources)
    complex_ = DependencyComplexBuilder(port=RustPfpMathAdapter()).build(parsed)
    assert "defect:clean_arch_violation:domain.order->infrastructure.db" in complex_.defect_descriptions
    assert any("circular_import" in defect for defect in complex_.defect_descriptions)
    assert len(complex_.d0[0]) == 2
    assert Fraction(3, 2) + 1 in complex_.edge_defects


def test_ast_parser_records_syntax_error():
    parsed = PythonSourceParser().parse({"domain.bad": "def broken(\n"})
    assert len(parsed.syntax_defects) == 1
    assert parsed.syntax_defects[0].defect_type == "syntax_error"


def test_pharmacy_persistence_and_legacy_template_shape(tmp_path: Path):
    seeder = PharmacySeeder(repo_root=tmp_path, byte_writer=filesystem_byte_writer, byte_source=filesystem_catalog_bytes)
    antibodies = seeder.farm_antibodies_from_defects(
        ["defect:circular_import:a<->b"], run_id="run-1", task_id="task-1"
    )
    assert len(antibodies) == 1
    assert antibodies[0].failure_class == "circular_import"
    assert antibodies[0].authority_effect == "None"
    assert seeder.catalog_file.exists()
    assert CANONICAL_ANTIBODY_TEMPLATES["circular_import"]["severity"] == "P0"


def test_text_projection_is_deterministic_and_normalized():
    projector = TextStateProjector(28)
    a = projector.project("primitive difference")
    b = projector.project("primitive difference")
    assert np.allclose(a, b)
    assert math.isclose(float(np.linalg.norm(a)), 1.0, rel_tol=0.0, abs_tol=1e-12)


def test_trace_policies_are_pure_and_legacy_compatible():
    classifier = PromptPerceptionClassifier()
    perception = classifier.classify("verify this claim?")
    assert perception.prompt_class == "Question"
    assert perception.morphism_type == "Verify"

    policy = TraceVerdictPolicy()
    residuals = policy.residuals(
        final_phi1=0.0, final_gamma2=0.0, final_active_count=0, rounds_completed=3
    )
    verdict = policy.verdict(residuals, terminal_status="PASS_TO_MASTER", failure_modes=())
    assert verdict["verdict"] == "CRYSTALLIZED"


def test_symbol_game_packet_compiler():
    packet = SymbolGamePacketCompiler.compile_text_problem(task_id="t", text_content="x")
    assert packet.task_id == "t"
    assert packet.authority_effect == "None"
    assert ObstructionScore(0, 0, 0).is_exact
