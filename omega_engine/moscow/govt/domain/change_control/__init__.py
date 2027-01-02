"""Domain models for Change Control bounded context."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .change_proposal import ChangeProposal
    from .change_proposal_promoted import ChangeProposalPromoted
    from .change_proposal_staged import ChangeProposalStaged
    from .change_status import ChangeStatus
    from .mutation_action import MutationAction
    from .mutation_item_v1 import MutationItemV1
    from .mutation_manifest_v1 import MutationManifestV1
    from .promotion_firewall import PromotionFirewall

__all__ = ['ChangeProposal', 'ChangeProposalPromoted', 'ChangeProposalStaged', 'ChangeStatus', 'MutationAction', 'MutationItemV1', 'MutationManifestV1', 'PromotionFirewall']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ChangeProposal': ('.change_proposal', 'ChangeProposal'),
    'ChangeProposalPromoted': ('.change_proposal_promoted', 'ChangeProposalPromoted'),
    'ChangeProposalStaged': ('.change_proposal_staged', 'ChangeProposalStaged'),
    'ChangeStatus': ('.change_status', 'ChangeStatus'),
    'MutationAction': ('.mutation_action', 'MutationAction'),
    'MutationItemV1': ('.mutation_item_v1', 'MutationItemV1'),
    'MutationManifestV1': ('.mutation_manifest_v1', 'MutationManifestV1'),
    'PromotionFirewall': ('.promotion_firewall', 'PromotionFirewall'),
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
