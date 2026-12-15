"""Shared PFP matrix owners load without Education or pytest import aliases."""

import subprocess
import sys
from pathlib import Path

import pytest
import tomllib

try:
    from setuptools import find_namespace_packages
except ModuleNotFoundError:
    from fnmatch import fnmatchcase

    def find_namespace_packages(where=".", include=("*",), exclude=()):
        root = Path(where)
        return [
            ".".join(p.relative_to(root).parts)
            for p in sorted(root.rglob("*"))
            if p.is_dir()
            and any(fnmatchcase(".".join(p.relative_to(root).parts), pat) for pat in include)
            and not any(fnmatchcase(".".join(p.relative_to(root).parts), pat) for pat in exclude)
        ]



def test_distribution_discovers_only_the_declared_pilot_runtime_subset(tmp_path):
    """Exercise setuptools with real directories, including forbidden evidence."""
    root = Path(__file__).resolve().parents[2]
    policy = tomllib.loads((root / "pyproject.toml").read_text(encoding="utf-8"))[
        "tool"
    ]["setuptools"]["packages"]["find"]
    allowed = {
        "omega_engine_pfp.tests.demo_004.e_formal_math.checker",
        "omega_engine_woland.tests.pilots.matrix",
        "omega_engine_woland.tests.pilots.relational_spacetime",
        "omega_engine_woland.tests.pilots.challenge_suite",
        "omega_engine_woland.tests.pilots.pilot_0000192",
        "omega_engine_education.domain",
    }
    forbidden = {
        "omega_engine_pfp.tests.other_test_helpers",
        "omega_engine_woland.tests.other_test_helpers",
        "omega_engine_woland.tests.pilots.pilot_0000193",
        "omega_engine_woland.tests.pilots.evidence.frozen_sources",
        "omega_engine_woland.tests.pilots.relational_spacetime.tests",
        "omega_engine_education.pilots.matrix",
        "omega_engine_education.pfp",
        "omega_engine_education.pfp.infrastructure",
    }
    for name in allowed | forbidden:
        directory = tmp_path.joinpath(*name.split("."))
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "runtime.py").write_text("VALUE = 1\n", encoding="utf-8")
    discovered = set(find_namespace_packages(
        where=str(tmp_path), include=policy["include"], exclude=policy["exclude"]
    ))
    assert allowed <= discovered
    assert not forbidden & discovered


@pytest.mark.parametrize("module", ["formal_matrix", "synthesis_matrix"])
def test_shared_matrix_owner_has_no_education_runtime_dependency(tmp_path, module):
    root = Path(__file__).resolve().parents[2]
    driver = """
import importlib
import importlib.abc
from pathlib import Path
import sys

root, name = sys.argv[1:]
sys.path.insert(0, root)

class MissingEducation(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname.split('.')[0] in {'omega_engine_education', 'omega_engine_projects'}:
            raise ModuleNotFoundError('Education and legacy aliases unavailable: ' + fullname)

sys.meta_path.insert(0, MissingEducation())
module = importlib.import_module('omega_engine_pfp.infrastructure.' + name)
assert Path(module.__file__).resolve() == Path(root) / 'omega_engine_pfp/infrastructure' / (name + '.py')
if name == 'formal_matrix':
    assert module.participant_view({'case_id': 'private', 'expected': 7, 'data': 2}, 'public') == {'case_id': 'public', 'data': 2}
    result = module.call_openrouter('', 'vendor/model', [{'role': 'user', 'content': 'public task'}])
    assert not result['ok'] and result['error'] == 'PFP_ACCOUNTED_GATEWAY_REQUIRED'
else:
    assert module.prompt_view({'case_id': 'private', 'expected': 7, 'data': 2}, 'public') == {'case_id': 'public', 'data': 2}
    result = module.call_model('', 'vendor/model', 'public system', 'public task', max_tokens=256, title='ownership control')
    assert not result.ok and result.error == 'PFP_ACCOUNTED_GATEWAY_REQUIRED'
assert not any(key.split('.')[0] in {'omega_engine_education', 'omega_engine_projects'} for key in sys.modules)
"""
    result = subprocess.run(
        [sys.executable, "-E", "-B", "-c", driver, str(root), module],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
    )
    assert result.returncode == 0, result.stderr
    assert not list(tmp_path.iterdir())
