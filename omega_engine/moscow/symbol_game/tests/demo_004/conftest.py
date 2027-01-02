"""Scoped import and collection configuration for relocated demo_004 challenges."""

from __future__ import annotations

import ast
import sys
import types
from pathlib import Path

import pytest

_DEMO_ROOT = Path(__file__).resolve().parent


def _register_legacy_challenge_namespace() -> None:
    """Bind omega_engine_projects.mssn_sn_symgam.challenges to demo_004 in-memory."""
    pkg_names = (
        "omega_engine_projects",
        "omega_engine_projects.mssn_sn_symgam",
        "omega_engine_projects.mssn_sn_symgam.challenges",
    )
    parent_mod = None
    for name in pkg_names:
        mod = sys.modules.get(name)
        if mod is None:
            mod = types.ModuleType(name)
            mod.__path__ = [str(_DEMO_ROOT)]  # type: ignore[attr-defined]
            sys.modules[name] = mod
        if parent_mod is not None:
            setattr(parent_mod, name.rsplit(".", 1)[-1], mod)
        parent_mod = mod


_register_legacy_challenge_namespace()


def _ensure_challenge_sys_path(path: Path) -> None:
    for parent in (path, *path.parents):
        if parent.parent.parent == _DEMO_ROOT and parent.name[:1] == "c":
            prefix = str(parent)
            for key, mod in list(sys.modules.items()):
                if key.split(".", 1)[0] in {
                    "checkers",
                    "reference_solver",
                    "exact_checker",
                    "independent_checker",
                    "dual_evaluator",
                    "schema_guard",
                    "runner",
                }:
                    mod_file = getattr(mod, "__file__", None) or ""
                    if not str(mod_file).startswith(prefix):
                        sys.modules.pop(key, None)
            for candidate in (
                parent / "reference_solver",
                parent / "judge_packet" / "checkers",
                parent / "judge_packet",
                parent,
            ):
                if candidate.is_dir():
                    s = str(candidate)
                    if s in sys.path:
                        sys.path.remove(s)
                    sys.path.insert(0, s)
            break


class _SupportSyntaxItem(pytest.Item):
    def __init__(self, *, module_path: Path, **kwargs) -> None:
        super().__init__(**kwargs)
        self.module_path = module_path

    def runtest(self) -> None:
        from _pytest.pathlib import import_path

        _register_legacy_challenge_namespace()
        _ensure_challenge_sys_path(self.module_path)
        tree = ast.parse(self.module_path.read_bytes(), filename=str(self.module_path))
        if self.module_path.name.startswith(("generate_", "commit_reveal_")):
            imports = ast.Module(
                body=[n for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom))],
                type_ignores=[],
            )
            ns = {"__file__": str(self.module_path), "__name__": self.module_path.stem}
            exec(compile(imports, str(self.module_path), "exec"), ns)
        else:
            import_path(self.module_path, root=self.config.rootpath, consider_namespace_packages=False)


class _SupportFileModule(pytest.Module):
    def collect(self):
        yield _SupportSyntaxItem.from_parent(
            self, name="test_support_module_syntax", module_path=self.path
        )


def pytest_pycollect_makemodule(module_path: Path, parent):
    _register_legacy_challenge_namespace()
    _ensure_challenge_sys_path(module_path)
    name = module_path.name
    if not (name.startswith("test_") or name.endswith("_test.py")):
        return _SupportFileModule.from_parent(parent, path=module_path)
    return None
