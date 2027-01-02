"""Constrained decoding, 2-polygraph confluence, antimorphic reversal, and information cohomology.

Pure domain package with zero outward dependencies.
AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .antimorphism import AntimorphismTransitionModel, EdgeInvolution, ProtectedDistinction, ReversalMap
    from .errors import DecodingError, DecodingRefusalCode, InvolutionIdentityError, ProtectedDistinctionCollapseError, RefusedZeroRetainedMassError, ZeroFloatViolationError

__all__ = ['AntimorphismTransitionModel', 'DecodingError', 'DecodingRefusalCode', 'EdgeInvolution', 'InvolutionIdentityError', 'ProtectedDistinction', 'ProtectedDistinctionCollapseError', 'RefusedZeroRetainedMassError', 'ReversalMap', 'ZeroFloatViolationError']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AntimorphismTransitionModel': ('.antimorphism', 'AntimorphismTransitionModel'),
    'EdgeInvolution': ('.antimorphism', 'EdgeInvolution'),
    'ProtectedDistinction': ('.antimorphism', 'ProtectedDistinction'),
    'ReversalMap': ('.antimorphism', 'ReversalMap'),
    'DecodingError': ('.errors', 'DecodingError'),
    'DecodingRefusalCode': ('.errors', 'DecodingRefusalCode'),
    'InvolutionIdentityError': ('.errors', 'InvolutionIdentityError'),
    'ProtectedDistinctionCollapseError': ('.errors', 'ProtectedDistinctionCollapseError'),
    'RefusedZeroRetainedMassError': ('.errors', 'RefusedZeroRetainedMassError'),
    'ZeroFloatViolationError': ('.errors', 'ZeroFloatViolationError'),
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
