"""Canonical OEOS CLI and loopback HTTP entrypoints."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .api import create_app
    from .cli import build_parser, main
    from .daemon import LocalOeosDaemon, OeosDaemonHandle

__all__ = ['LocalOeosDaemon', 'OeosDaemonHandle', 'build_parser', 'create_app', 'main']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'create_app': ('.api', 'create_app'),
    'build_parser': ('.cli', 'build_parser'),
    'main': ('.cli', 'main'),
    'LocalOeosDaemon': ('.daemon', 'LocalOeosDaemon'),
    'OeosDaemonHandle': ('.daemon', 'OeosDaemonHandle'),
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
