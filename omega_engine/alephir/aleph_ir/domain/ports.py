"""Domain ports (Dependency Inversion boundaries) for Aleph IR.

AuthorityEffect: None.

Protocols only: concrete SQLite, subprocess, Lean, and Rust IPC adapters live
under `aleph_ir.infrastructure`.
"""
from __future__ import annotations

from typing import Any, Mapping, Protocol, Sequence

from .rop import DomainError, Result


class LeanDemandCheckerPort(Protocol):
    """Port for running the compiled Lean `aleph-demand-check` executable."""

    def check_demand(
        self,
        carrier: Sequence[Any],
        report: Mapping[Any, Any],
        demands: Mapping[str, Mapping[Any, Any]],
        transitions: Mapping[str, Mapping[Any, Any]] | None = None,
    ) -> dict[str, Any]: ...


class EngineRunnerPort(Protocol):
    """Port for invoking the compiled Rust `aleph-ir` engine."""

    def run_command(
        self,
        args: list[str],
        *,
        stdin_bytes: bytes | None = None,
        timeout_s: float = 120.0,
    ) -> Result[Any, DomainError]: ...


class InventoryRepositoryPort(Protocol):
    """Port for persistent source inventory state."""

    def get(self, relpath: str) -> Any: ...

    def mark(self, relpath: str, **updates: Any) -> Any: ...


class CorpusRepositoryPort(Protocol):
    """Port for persistent declaration and expression-DAG storage."""

    def query(self, *, name: str | None = None, limit: int = 20) -> Any: ...

    def inspect(self, decl_id: int) -> Any: ...


class LeanVerifierPort(Protocol):
    """Port for kernel verification of candidate declaration pairs."""

    def verify_pairs(self, pairs: Sequence[Any], **kwargs: Any) -> Any: ...
