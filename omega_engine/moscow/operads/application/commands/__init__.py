"""Commands and Command Handlers for OEWAS V3."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .compile_catalog import CompileCatalogHandler
    from .compile_catalog_command import CompileCatalogCommand
    from .compile_licensed_term import CompileLicensedTermHandler
    from .compile_licensed_term_command import CompileLicensedTermCommand
    from .compile_projection import CompileProjectionHandler
    from .compile_projection_command import CompileProjectionCommand
    from .verify_catalog import VerifyCatalogHandler
    from .verify_catalog_command import VerifyCatalogCommand

__all__ = [
    "CompileCatalogCommand",
    "CompileCatalogHandler",
    "CompileLicensedTermCommand",
    "CompileLicensedTermHandler",
    "CompileProjectionCommand",
    "CompileProjectionHandler",
    "VerifyCatalogCommand",
    "VerifyCatalogHandler",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "CompileCatalogCommand": (".compile_catalog_command", "CompileCatalogCommand"),
    "CompileCatalogHandler": (".compile_catalog", "CompileCatalogHandler"),
    "CompileLicensedTermCommand": (".compile_licensed_term_command", "CompileLicensedTermCommand"),
    "CompileLicensedTermHandler": (".compile_licensed_term", "CompileLicensedTermHandler"),
    "CompileProjectionCommand": (".compile_projection_command", "CompileProjectionCommand"),
    "CompileProjectionHandler": (".compile_projection", "CompileProjectionHandler"),
    "VerifyCatalogCommand": (".verify_catalog_command", "VerifyCatalogCommand"),
    "VerifyCatalogHandler": (".verify_catalog", "VerifyCatalogHandler"),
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
