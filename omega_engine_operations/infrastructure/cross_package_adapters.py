"""Composition seam for the other packages' concrete adapters. AuthorityEffect: None.

Operations use cases name no other package's infrastructure. They call these
functions, which import lazily so that importing a use case stays light.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any


def default_native_operation_port() -> Any:
    """The Woland default native-operation port (a ``NativeOperationPort``)."""
    from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort

    return DefaultNativeOperationPort()


def sqlite_task_store() -> Any:
    """A fresh in-process operating-system task store."""
    from omega_engine_operating_system.infrastructure import SqliteTaskStore

    return SqliteTaskStore()


def create_oeop_container(*, workspace_root: Path) -> Any:
    """The OEOP container, mountable router included."""
    from omega_engine.moscow.operads.infrastructure.bootstrap import create_oeop_container as create

    return create(workspace_root=workspace_root)

