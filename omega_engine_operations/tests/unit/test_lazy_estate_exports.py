"""Package exports remain usable without importing their whole dependency tree."""

import subprocess
import sys
from pathlib import Path

import pytest


@pytest.mark.parametrize(
    "package, export, child, attribute",
    [
        ("omega_engine.moscow.operads.domain.events", "DomainEventV3", "domain_event_v3", "DomainEventV3"),
        ("omega_engine.moscow.operads.domain.governance_digest", "Finding", "finding", "Finding"),
        ("omega_engine.moscow.operads.infrastructure.operad", "NativeWorkflowHostAdapter", "native_host_workflow_adapter", "NativeWorkflowHostAdapter"),
        ("omega_engine.moscow.symbol_game.domain.bounded_contexts.mathematics", "tower", "tower", None),
        ("omega_engine.moscow.symbol_game.domain.bounded_contexts.governance", "TypeRegister", "type_register", "TypeRegister"),
        ("omega_engine.moscow.symbol_game.domain.bounded_contexts.symbol_game.prompt_artifact", "PromptArtifactV1", "entity", "PromptArtifactV1"),
        ("omega_engine.moscow.symbol_game.domain.bounded_contexts.symbol_game.routing", "PolicyScore", "score", "PolicyScore"),
        ("omega_engine.moscow.symbol_game.infrastructure.teaching.consistency_teaching", "tasks", "tasks", None),
        ("omega_engine_ppo.architecture_review.099_project_anomalon.000_the_alpha_engine_replayable_harness.alpha_engine", "refusal", "refusal", None),
    ],
)
def test_exports_are_lazy_and_keep_child_identity(package, export, child, attribute):
    script = """
import importlib
import sys

package_name, export, child, attribute = sys.argv[1:]
package = importlib.import_module(package_name)
assert not any(name.startswith(package_name + '.') for name in sys.modules)
assert export in dir(package)
value = getattr(package, export)
module = importlib.import_module(package_name + '.' + child)
expected = getattr(module, attribute) if attribute else module
assert value is expected
assert getattr(package, export) is value
try:
    getattr(package, 'not_an_export')
except AttributeError:
    pass
else:
    raise AssertionError('unknown export accepted')
"""
    result = subprocess.run(
        [sys.executable, "-c", script, package, export, child, attribute or ""],
        cwd=Path(__file__).resolve().parents[3],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_harness_code_shadow_keeps_real_debugger_api_without_research_imports():
    root = Path(__file__).resolve().parents[3]
    harness = root / "omega_engine_ppo/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness"
    script = """
import sys
sys.path.insert(0, sys.argv[1])
import code
import pdb
assert code.__file__.endswith('__init__.py')
assert 'code.agency' not in sys.modules
assert 'code.pipeline' not in sys.modules
assert not any(name.startswith('research.') for name in sys.modules)
scope = {}
console = code.InteractiveConsole(scope)
assert console.runsource('answer = 6 * 7') is False
assert scope['answer'] == 42
assert code.compile_command('answer = 42') is not None
assert callable(code.interact)
assert isinstance(pdb.Pdb(), pdb.Pdb)
"""
    result = subprocess.run(
        [sys.executable, "-I", "-c", script, str(harness)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert result.returncode == 0, result.stdout + result.stderr
