"""Paper Edition & Scaffolding Use Case.

Provides scaffolding, harmonization, auto-rebuild, and republication lifecycle
management for CODA research papers.
AuthorityEffect: None.
"""

from __future__ import annotations

from .scaffold import align_paper_package, scaffold_paper_package

__all__ = ["scaffold_paper_package", "align_paper_package", "rebuild_package"]


def __getattr__(name: str):
    if name == "rebuild_package":
        from .rebuild import rebuild_package

        return rebuild_package
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
