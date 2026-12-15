"""Target resolution bounded context package."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.baseline import BaselineManager
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.gate import LeanTargetResolutionGate
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.parser import LakefileParser
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.resolver import TargetResolver

__all__ = ['BaselineManager', 'LakefileParser', 'LeanTargetResolutionGate', 'TargetResolver']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'BaselineManager': ('omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.baseline', 'BaselineManager'),
    'LeanTargetResolutionGate': ('omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.gate', 'LeanTargetResolutionGate'),
    'LakefileParser': ('omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.parser', 'LakefileParser'),
    'TargetResolver': ('omega_engine_applications.omega_codex_apps.codex_papers.use_cases.mechanization.target_resolution.resolver', 'TargetResolver'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
