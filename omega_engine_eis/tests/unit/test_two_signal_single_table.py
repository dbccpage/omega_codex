"""One Python disposition table: the danger gate. AuthorityEffect: None."""

from __future__ import annotations

import ast
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_epistemic_immune_system.domain.danger_gate import (
    GuardDisposition,
    ImmuneEvaluationEngineV1,
    TwoSignalDangerGate,
    TwoSignalRegulatorV1,
)
from omega_engine_epistemic_immune_system.domain.danger_signals import SignalIndependenceRefusal
from omega_engine_epistemic_immune_system.domain.value_objects import (
    DangerDecision,
    DangerSeverity,
    Signal1Match,
    Signal2Danger,
)

REPO = Path(__file__).resolve().parents[3]
LEGACY_EXCEPTIONS = {"TwoSignalDangerGate.evaluate_conjunction": "D-wo_006-4"}
NAMED_LEGACY_TABLES = {
    "TwoSignalDangerGate.evaluate_conjunction": "D-wo_006-4",
    "pfp_turn_loop::danger_gate": "D-wo_006-4",
    "pfp_immune::handle_decide": "D-wo_006-4",
    "omega_prompt_civilization::immune::danger_gate": "D-wo_006-4",
}
_DISPOSITION_NAMES = frozenset({DangerDecision.__name__, GuardDisposition.__name__})


def _match() -> Signal1Match:
    return Signal1Match("model-verdict", "verified", Fraction(1), 0)


def _danger(defects: int = 1, observer: str = "host.ast_parse", kind: str = "REPLAY_FAILURE") -> Signal2Danger:
    return Signal2Danger(
        danger_type=kind,
        severity=DangerSeverity.HIGH,
        defect_count=defects,
        evidence_digest="sha256:" + "b" * 64,
        observer_id=observer,
    )


def _returns_disposition_literal(fn: ast.AST) -> bool:
    for node in ast.walk(fn):
        if not isinstance(node, ast.Return) or node.value is None:
            continue
        for inner in ast.walk(node.value):
            if (
                isinstance(inner, ast.Attribute)
                and isinstance(inner.value, ast.Name)
                and inner.value.id in _DISPOSITION_NAMES
            ):
                return True
    return False


def _disposition_tables() -> set[str]:
    listed = subprocess.run(
        ["git", "ls-files", "*.py"],
        cwd=REPO,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    found: set[str] = set()
    for rel in listed:
        parts = Path(rel).parts
        if "tests" in parts:
            continue
        source = (REPO / rel).read_text(encoding="utf-8")
        tree = ast.parse(source)
        for node in tree.body:
            if isinstance(node, ast.ClassDef):
                for item in node.body:
                    if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and _returns_disposition_literal(item):
                        found.add(f"{node.name}.{item.name}")
            elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and _returns_disposition_literal(node):
                found.add(node.name)
    return found


def test_rust_evaluate_signals_has_no_caller_outside_the_owner():
    out = subprocess.run(
        ["git", "grep", "-n", "evaluate_signals(", "--", "omega_engine/crates_rs/*.rs"],
        cwd=REPO,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    callers = {line.split(":", 1)[0] for line in out}
    assert callers <= {
        "omega_engine/crates_rs/omega_epistemic_immune_system/src/signal_gate.rs",
        "omega_engine/crates_rs/tests/omega_epistemic_immune_system/signal_gate_parity.rs",
    }


def test_regulator_signal2_alone_matches_gate():
    danger = _danger()
    gate = TwoSignalDangerGate.evaluate_independent(
        (),
        danger,
        detector_id="regex",
        detector_predicates=frozenset(),
        offsets_are_content=True,
    )
    out = TwoSignalRegulatorV1().evaluate("x = 1\n", (), danger, detector_id="regex")
    assert out.decision is gate.decision is DangerDecision.DIAGNOSTIC_ONLY
    assert out.action == "HOLD_OR_REPAIR"


def test_regulator_zero_defect_danger_is_not_signal2():
    out = TwoSignalRegulatorV1().evaluate("x = 1\n", (), _danger(defects=0), detector_id="regex")
    assert out.decision is DangerDecision.TOLERATED


def test_engine_refuses_model_authored_danger():
    with pytest.raises(SignalIndependenceRefusal) as err:
        ImmuneEvaluationEngineV1().evaluate(
            custody="human_admitted",
            target_scope="s",
            matches=(_match(),),
            danger=_danger(observer="LLM"),
            detector_id="regex",
        )
    assert err.value.code == "TWO_SIGNAL_COLLAPSE"


def test_engine_refuses_a_bare_bool_danger():
    with pytest.raises(TypeError, match="IMMUNE_DANGER_MUST_BE_TYPED"):
        ImmuneEvaluationEngineV1().evaluate(
            custody="human_admitted",
            target_scope="s",
            detector_match=True,
            independent_danger=True,
        )


def test_no_python_table_decides_outside_the_gate():
    assert len(NAMED_LEGACY_TABLES) == 4
    assert _disposition_tables() == {"TwoSignalDangerGate.evaluate"} | set(LEGACY_EXCEPTIONS)


def test_named_legacy_tables_are_the_four_census_exceptions():
    assert set(NAMED_LEGACY_TABLES) == {
        "TwoSignalDangerGate.evaluate_conjunction",
        "pfp_turn_loop::danger_gate",
        "pfp_immune::handle_decide",
        "omega_prompt_civilization::immune::danger_gate",
    }
    assert set(LEGACY_EXCEPTIONS) <= set(NAMED_LEGACY_TABLES)
