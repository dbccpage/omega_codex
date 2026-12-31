"""Pontius Pilate Bridge — Python wrapper for tower auditing."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from anomalon_kernel.courage.infrastructure.logging import get_logger

log = get_logger(__name__)


def _rust():
    """Lazy import of the Rust extension module."""
    import anomalon_core

    return anomalon_core


def _resolve_ascent_root() -> str:
    """Auto-resolve ascent root from package location."""
    return str(Path(__file__).resolve().parents[2] / "omega_core" / "src" / "ascent")


def _resolve_registry() -> str:
    """Auto-resolve master registry from ascent root."""
    return str(Path(_resolve_ascent_root()) / ".codex" / "master_registry.yaml")


def audit_tower(
    ascent_root: str | None = None, registry: str | None = None
) -> dict[str, Any]:
    """Run a full Pontius Pilate tower audit, returning the result as a dict."""
    root = ascent_root or _resolve_ascent_root()
    reg = registry or _resolve_registry()
    log.info("audit_tower", ascent_root=root, registry=reg)
    return json.loads(_rust().audit_tower(root, reg))


def audit_foundations(
    ascent_root: str | None = None, registry: str | None = None
) -> dict[str, Any]:
    """Run mathematical foundations validation (Papers 000-005), returning result as a dict."""
    root = ascent_root or _resolve_ascent_root()
    reg = registry or _resolve_registry()
    log.info("audit_foundations", ascent_root=root, registry=reg)
    return json.loads(_rust().audit_foundations(root, reg))


def get_foundations(ascent_root: str | None = None) -> dict[str, Any]:
    """Load the mathematical foundations YAML codex as a dict."""
    root = ascent_root or _resolve_ascent_root()
    log.info("get_foundations", ascent_root=root)
    pp = _rust().PontiusPilate(root)
    return json.loads(pp.get_foundations_json())
