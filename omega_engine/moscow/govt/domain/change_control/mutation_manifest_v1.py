"""Mutation Manifest V1 for Change Control.

AuthorityEffect: None.
"""

import hashlib
import json
from dataclasses import dataclass, field
from typing import Sequence

from .mutation_item_v1 import MutationItemV1


def compute_manifest_sha256(items: Sequence[MutationItemV1]) -> str:
    """Deterministic canonical hash of mutation items."""
    canonical_items = [
        {
            "path": item.path,
            "action": item.action.value,
            "expected_old_blob_oid": item.expected_old_blob_oid,
            "new_blob_oid": item.new_blob_oid,
            "content_sha256": item.content_sha256,
        }
        for item in sorted(items, key=lambda x: x.path)
    ]
    raw = json.dumps(canonical_items, separators=(",", ":"), sort_keys=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


@dataclass(frozen=True, slots=True, eq=True)
class MutationManifestV1:
    """Immutable collection of file mutations with canonical hash."""

    items: tuple[MutationItemV1, ...]
    manifest_sha256: str = field(default="")

    def __post_init__(self) -> None:
        if not self.manifest_sha256:
            object.__setattr__(self, "manifest_sha256", compute_manifest_sha256(self.items))

    @classmethod
    def empty(cls) -> "MutationManifestV1":
        """Return a valid empty mutation manifest."""
        return cls(items=())
