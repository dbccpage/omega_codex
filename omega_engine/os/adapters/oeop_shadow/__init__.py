"""WAS shadow adapter for the OEOS host boundary.

Produces deterministic, effect-free evaluations under a bounded HostCapability.
AuthorityEffect: None.
"""

from .adapter import WasShadowHostAdapter
from .models import ApplicationReceipt, HostCapability, ReplayReceipt

__all__ = [
    "ApplicationReceipt",
    "HostCapability",
    "ReplayReceipt",
    "WasShadowHostAdapter",
]
