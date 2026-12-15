"""Domain ports for the research workbench.

Concrete filesystem, process, and import adapters live in infrastructure.
This module does not import them.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Optional, Protocol, runtime_checkable

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.boundary import (
    PaperFolderFacts,
    SourceLoad,
    VerifierExecution,
)
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoRun, SourceDescriptor


@runtime_checkable
class SourceLoaderPort(Protocol):
    """Port for loading an explicitly declared source implementation."""

    def __call__(self, descriptor: SourceDescriptor) -> SourceLoad: ...


@runtime_checkable
class RepositoryRootPort(Protocol):
    """Port that resolves the checkout root without the domain touching the disk."""

    def __call__(self) -> Result[Path, Refusal]: ...


@runtime_checkable
class PaperInventoryPort(Protocol):
    """Port for directory facts used by the read-only paper catalog."""

    def __call__(self, folder: Path) -> PaperFolderFacts: ...


@runtime_checkable
class VerifierPort(Protocol):
    """Port for running one paper verifier script."""

    def __call__(
        self,
        paper_dir: Path,
        command: Optional[tuple[str, ...]],
        timeout: float,
    ) -> Result[VerifierExecution, Refusal]: ...


@runtime_checkable
class ReceiptStorePort(Protocol):
    """Port for writing and rereading a demo receipt."""

    def write_run(self, run: DemoRun, output_dir: Path) -> tuple[Path, Path]: ...

    def read_replay(self, path: Path) -> object: ...


__all__ = [
    "PaperInventoryPort",
    "ReceiptStorePort",
    "RepositoryRootPort",
    "SourceLoaderPort",
    "VerifierPort",
]
