"""One named observation schema's direct-import boundary, not estate purity.

The same AST guard checks the reached source and planted prohibited edges.
Dynamic imports and inherited package initialization are outside this witness.
"""

import ast
import importlib
import importlib.util
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_governance.anomalon_councils import cognitive_warfare_evaluator

_MODULE = (
    "omega_engine_governance.domain.cognitive_observations."
    "exploit_indicator_observation"
)
_REPO_ROOT = Path(__file__).resolve().parents[3]
_SOURCE = (
    _REPO_ROOT
    / "omega_engine_governance"
    / "domain/cognitive_observations/exploit_indicator_observation.py"
)
_OUTER_COMPONENTS = {
    "anomalon_councils",
    "use_cases",
    "infrastructure",
    "controllers",
    "entrypoints",
    "frontend",
}
_IO_ROOTS = {"pathlib", "sqlite3", "subprocess"}


def _prohibited_imports(source):
    def forbidden(name):
        return bool(_OUTER_COMPONENTS.intersection(name.split("."))) or (
            name.partition(".")[0] in _IO_ROOTS
        )

    findings = []
    for node in ast.walk(ast.parse(source, filename=str(_SOURCE))):
        if isinstance(node, ast.Import):
            names = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            base = node.module or ""
            if node.level:
                base = importlib.util.resolve_name(
                    "." * node.level + base, _MODULE.rpartition(".")[0]
                )
            names = (
                [base]
                if forbidden(base)
                else [f"{base}.{alias.name}" for alias in node.names]
            )
        else:
            continue
        findings.extend(name for name in names if forbidden(name))
    return sorted(findings)


def _named_source():
    assert _SOURCE.is_file(), f"required observation source is missing: {_SOURCE}"
    return _SOURCE.read_text(encoding="utf-8")


def test_canonical_domain_observation_is_reached_without_prohibited_imports():
    source = _named_source()
    module = importlib.import_module(_MODULE)
    assert Path(module.__file__).resolve() == _SOURCE
    assert module.ExploitIndicatorObservation.__module__ == _MODULE
    result = cognitive_warfare_evaluator.CognitiveWarfareEvaluator.evaluate_exploit(
        "alpha", ["alpha"], "unverified-label"
    )
    assert type(result) is Ok
    assert type(result.value) is module.ExploitIndicatorObservation
    assert result.value.matched_indicators == ("alpha",)
    assert result.value.authority_effect == "None"
    assert _prohibited_imports(source) == []
    assert not hasattr(cognitive_warfare_evaluator, "ExploitIndicatorObservation")


@pytest.mark.parametrize(
    ("plant", "expected"),
    [
        (
            "from omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator import CognitiveWarfareEvaluator",
            "omega_engine_governance.anomalon_councils.cognitive_warfare_evaluator",
        ),
        (
            "from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway",
            "omega_engine_woland.infrastructure.providers.gateway",
        ),
        ("from ... import infrastructure", "omega_engine_governance.infrastructure"),
        ("import sqlite3", "sqlite3"),
        ("import subprocess", "subprocess"),
        ("from pathlib import Path", "pathlib"),
    ],
)
def test_same_source_guard_detects_planted_outer_process_and_storage_imports(
    plant, expected
):
    source = _named_source()
    assert _prohibited_imports(source) == []
    assert _prohibited_imports(source + "\n" + plant + "\n") == [expected]


def test_comments_and_strings_are_not_imports_and_domain_imports_remain_allowed():
    source = _named_source()
    harmless = (
        "\n# import sqlite3\n"
        "'from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway'\n"
        "from omega_engine_governance.domain.ingress import limits\n"
    )
    assert _prohibited_imports(source + harmless) == []
