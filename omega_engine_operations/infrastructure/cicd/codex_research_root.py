"""Locate the Omega Codex research package beside this checkout.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path

CODEX_RESEARCH_PACKAGE_ABSENT = "CODEX_RESEARCH_PACKAGE_ABSENT"


def codex_research_package() -> Path | None:
    """Return ``atlas/research`` when that package is present."""

    override = os.environ.get("OMEGA_CODEX_ROOT")
    if override:
        root = Path(override)
    else:
        root = Path(__file__).resolve().parents[3].parent / "omega_codex"
    package = root / "atlas" / "research"
    if (package / "__init__.py").is_file():
        return package
    return None


def install_research_package() -> bool:
    """Put the Codex package on ``sys.path`` under its historical import name."""

    package = codex_research_package()
    if package is None:
        return False
    repo = str(package.parents[1])
    if repo not in sys.path:
        sys.path.insert(0, repo)
    try:
        import atlas.research as research
    except ImportError:
        return False
    sys.modules["omega_engine_research_papers"] = research
    return True


__all__ = [
    "CODEX_RESEARCH_PACKAGE_ABSENT",
    "codex_research_package",
    "install_research_package",
]
