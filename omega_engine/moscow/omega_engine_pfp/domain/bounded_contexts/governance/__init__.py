"""Governance Bounded Context.

AuthorityEffect: None.

Holds type registries, the legacy immune turn loop, documentation
integrity models and the MSS-N research grammar.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from . import (
        documentation_integrity,
        immune,
        mssn_research,
        type_register,
    )
    from .type_register import (
        DerivedType,
        ModulePath,
        ModuleRow,
        NameCollision,
        OverlapGroup,
        Source,
        Status,
        TypeRef,
        TypeRegister,
        World,
        YamlRef,
        YamlRole,
    )

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "DerivedType": (".type_register", "DerivedType"),
    "ModulePath": (".type_register", "ModulePath"),
    "ModuleRow": (".type_register", "ModuleRow"),
    "NameCollision": (".type_register", "NameCollision"),
    "OverlapGroup": (".type_register", "OverlapGroup"),
    "Source": (".type_register", "Source"),
    "Status": (".type_register", "Status"),
    "TypeRef": (".type_register", "TypeRef"),
    "TypeRegister": (".type_register", "TypeRegister"),
    "World": (".type_register", "World"),
    "YamlRef": (".type_register", "YamlRef"),
    "YamlRole": (".type_register", "YamlRole"),
    "documentation_integrity": (".documentation_integrity", None),
    "immune": (".immune", None),
    "mssn_research": (".mssn_research", None),
    "type_register": (".type_register", None),
}

__all__ = [
    "DerivedType",
    "ModulePath",
    "ModuleRow",
    "NameCollision",
    "OverlapGroup",
    "Source",
    "Status",
    "TypeRef",
    "TypeRegister",
    "World",
    "YamlRef",
    "YamlRole",
    "documentation_integrity",
    "immune",
    "mssn_research",
    "type_register",
]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
