"""Collect maintained tests and execute every frozen suite in isolation.

Archived versions use unqualified CLI imports, so importing them in this process
would reuse the maintained generator/scorer. Run each archive's entire unittest
suite in a fresh process and a disposable copy; never mutate a sealed capsule.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import pytest

_SCRIPT_DIRECTORY = str(Path(__file__).resolve().parent)
if _SCRIPT_DIRECTORY not in sys.path:
    sys.path.insert(0, _SCRIPT_DIRECTORY)


class ArchivedSuite(pytest.File):
    def collect(self):
        yield ArchivedSuiteItem.from_parent(self, name='isolated-frozen-unittest-suite')


class ArchivedSuiteItem(pytest.Item):
    def runtest(self):
        directory = Path(tempfile.mkdtemp(prefix='workbench-archived-suite-'))
        source = self.path.parent
        for member in source.iterdir():
            if member.is_file():
                shutil.copyfile(member, directory/member.name)
        # -E ignores ambient PYTHONPATH; the copied CLI directory owns imports.
        result = subprocess.run([sys.executable, '-B', '-E', '-m', 'unittest', '-v', 'test_bench'], cwd=directory, capture_output=True, text=True)
        if result.returncode:
            pytest.fail(f'Archived suite {source} failed in {directory}:\n{result.stdout}\n{result.stderr}')


def pytest_pycollect_makemodule(module_path, parent):
    path = Path(module_path)
    if path.name == 'test_bench.py' and path.parent.name == 'implementation-used' and 'evidence' in path.parts:
        return ArchivedSuite.from_parent(parent, path=module_path)
    return None
