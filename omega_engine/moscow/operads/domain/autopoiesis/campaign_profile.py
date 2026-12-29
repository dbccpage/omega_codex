"""Campaign profile, phase caps, and digest requirements for research harnesses.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType


ALLOWED_FILES = frozenset({"prompt.txt", "workflow.json", "search_policy.py", "context_policy.py"})
DEFAULT_PHASE_CAPS: MappingProxyType[str, int] = MappingProxyType({
    "preflight": 2_000_000,
    "discovery": 16_000_000,
    "transfer": 10_000_000,
    "ablations": 6_000_000,
    "ignition": 4_000_000,
    "retry": 2_000_000,
})
PHASE_CAPS = DEFAULT_PHASE_CAPS


@dataclass(frozen=True)
class CampaignProfileV1:
    profile_id: str = "oeop.campaign-profile.v1"
    inner_model: str = "claude-haiku-5-5"
    outer_model: str = "claude-sonnet-5-5"
    phase_caps: MappingProxyType[str, int] = DEFAULT_PHASE_CAPS
    version: str = "v1"

    def __post_init__(self) -> None:
        if type(self.phase_caps) is not MappingProxyType:
            object.__setattr__(self, "phase_caps", MappingProxyType(dict(self.phase_caps)))
        for k, v in self.phase_caps.items():
            if type(k) is not str or type(v) is not int or v < 0:
                raise ValueError("INVALID_PHASE_CAP")
        if type(self.inner_model) is not str or not self.inner_model:
            raise ValueError("INVALID_INNER_MODEL")
        if type(self.outer_model) is not str or not self.outer_model:
            raise ValueError("INVALID_OUTER_MODEL")

    @property
    def ceiling(self) -> int:
        return sum(self.phase_caps.values())


def require_digest(value: object) -> None:
    if (
        type(value) is not str
        or len(value) != 64
        or any(c not in "0123456789abcdef" for c in value)
    ):
        raise ValueError("INVALID_DIGEST")


__all__ = [
    "ALLOWED_FILES",
    "DEFAULT_PHASE_CAPS",
    "PHASE_CAPS",
    "CampaignProfileV1",
    "require_digest",
]
