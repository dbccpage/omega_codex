from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .evidence_status import EvidenceStatus
    from .observation_record import ObservationRecord
    from .evidence_binding import EvidenceBinding

__all__ = ['EvidenceStatus', 'ObservationRecord', 'EvidenceBinding']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'EvidenceStatus': ('.evidence_status', 'EvidenceStatus'),
    'ObservationRecord': ('.observation_record', 'ObservationRecord'),
    'EvidenceBinding': ('.evidence_binding', 'EvidenceBinding'),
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
