"""Immutable bout events. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass

from omega_engine_cognitive_operations.domain.value_objects import (
    BoutId,
    ContentDigest,
    ProbeId,
    SubjectKind,
)


def digest_payload(payload: object) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return "sha256:" + hashlib.sha256(raw.encode("ascii")).hexdigest()


def content_digest(raw: bytes) -> ContentDigest:
    return ContentDigest("sha256:" + hashlib.sha256(raw).hexdigest())


@dataclass(frozen=True, slots=True, eq=True)
class DomainEvent:
    event_id: str
    bout_id: str
    index: int
    name: str
    body: tuple[tuple[str, str], ...]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("event AuthorityEffect is None")


def make_event(bout_id: str, index: int, name: str, body: dict[str, str]) -> DomainEvent:
    pairs = tuple(sorted((key, value) for key, value in body.items()))
    event_id = digest_payload(
        {
            "authority_effect": "None",
            "body": dict(pairs),
            "bout_id": bout_id,
            "index": index,
            "name": name,
        }
    )
    return DomainEvent(
        event_id=event_id,
        bout_id=bout_id,
        index=index,
        name=name,
        body=pairs,
    )


def bout_identity(
    kind: SubjectKind,
    path: str,
    probes: tuple[ProbeId, ...],
    digest: ContentDigest,
    catalog_digest: str | None = None,
) -> BoutId:
    payload: dict[str, object] = {
        "catalog_digest": catalog_digest if catalog_digest is not None else "none",
        "digest": digest.value,
        "kind": kind.value,
        "path": path,
        "probes": [probe.value for probe in probes],
    }
    return BoutId(digest_payload(payload))
