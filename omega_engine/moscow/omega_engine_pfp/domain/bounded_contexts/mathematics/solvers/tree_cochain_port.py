"""Port to the native tree-cochain actions (omega_homology::tree_cochain_wire).

The spanning tree, cycles, potentials, chord repair, simplicial retraction
loop and retraction-turn evidence are computed by the host. This module only
holds the port binding and the typed refusal. AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any, Protocol, runtime_checkable


class TreeCochainRefusal(ValueError):
    """A typed refusal from the tree-cochain host actions, or their absence."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


@runtime_checkable
class TreeCochainPort(Protocol):
    """Answers one tree-cochain host action with its decoded result."""

    def tree_cochain(self, action: str, payload: Mapping[str, Any]) -> Mapping[str, Any]: ...


_PORT: TreeCochainPort | None = None


def set_tree_cochain_port(port: TreeCochainPort | None) -> None:
    global _PORT
    _PORT = port


def tree_cochain_port_bound() -> bool:
    return _PORT is not None


def call_tree_cochain(action: str, payload: Mapping[str, Any]) -> Mapping[str, Any]:
    """Ask the bound port; an unbound port is a refusal, never a local fallback."""
    if _PORT is None:
        raise TreeCochainRefusal(
            "TREE_COCHAIN_PORT_UNBOUND",
            f"{action} needs the native tree-cochain port and none is bound",
        )
    return _PORT.tree_cochain(action, payload)


__all__ = [
    "TreeCochainPort",
    "TreeCochainRefusal",
    "call_tree_cochain",
    "set_tree_cochain_port",
    "tree_cochain_port_bound",
]
