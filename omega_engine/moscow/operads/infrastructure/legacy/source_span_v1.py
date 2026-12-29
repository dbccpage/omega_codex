from __future__ import annotations
import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any
from .models import (
    DECLARATION_STRICT_EXPLICIT,
    CatalogAntiSkillRefV1,
    EstateCatalogSnapshotV1,
    SkillOperationV1,
)
from .catalog_v2_support import (
    LIFECYCLE_STATES,
    SCHEMA_ESTATE_CATALOG_V2,
    SOURCE_ROLES,
    _authority_none,
    _integer,
    _sha256,
    _text,
    _tuple_text,
    canonical_json_bytes,
)


@dataclass(frozen=True)
class SourceSpanV1:
    source_path: str
    start_byte: int
    end_byte: int
    source_digest: str
    content_digest: str

    def __post_init__(self) -> None:
        _text(self.source_path, "source_path")
        _integer(self.start_byte, "start_byte")
        _integer(self.end_byte, "end_byte", minimum=self.start_byte + 1)
        _sha256(self.source_digest, "source_digest")
        _sha256(self.content_digest, "content_digest")

    def verify(self, raw: bytes) -> None:
        if type(raw) is not bytes:
            raise TypeError("source bytes must be exact bytes")
        source_digest = f"sha256:{hashlib.sha256(raw).hexdigest()}"
        if source_digest != self.source_digest:
            raise ValueError("source span file digest mismatch")
        if self.end_byte > len(raw):
            raise ValueError("source span exceeds source bytes")
        content = raw[self.start_byte : self.end_byte]
        content_digest = f"sha256:{hashlib.sha256(content).hexdigest()}"
        if content_digest != self.content_digest:
            raise ValueError("source span content digest mismatch")

    def to_dict(self) -> dict[str, Any]:
        return {
            "source_path": self.source_path,
            "start_byte": self.start_byte,
            "end_byte": self.end_byte,
            "source_digest": self.source_digest,
            "content_digest": self.content_digest,
        }
