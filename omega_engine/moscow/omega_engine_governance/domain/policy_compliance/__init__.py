from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .rule_disposition import RuleDisposition
    from .compensating_control import CompensatingControl
    from .deviation_record import DeviationRecord

__all__ = ['RuleDisposition', 'CompensatingControl', 'DeviationRecord']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'RuleDisposition': ('.rule_disposition', 'RuleDisposition'),
    'CompensatingControl': ('.compensating_control', 'CompensatingControl'),
    'DeviationRecord': ('.deviation_record', 'DeviationRecord'),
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
