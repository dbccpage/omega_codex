from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
from types import MappingProxyType
from typing import Any
from omega_engine.moscow.operads.domain.value_objects.authority import AuthorityEffect
from .models_support import (
    ADMITTED_COLOURS,
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STATUSES,
    DECLARATION_STRICT_EXPLICIT,
    DIGEST_PATTERN,
    NAME_PATTERN,
    _validate_authority_none,
    _validate_digest,
    _validate_name,
    normalize_estate_path,
)


@dataclass(frozen=True)
class LegacyEstateSnapshotV1:
    """Raw snapshot of the unparsed legacy-current estate files."""

    snapshot_id: str
    raw_files: MappingProxyType[str, bytes]
    file_hashes: MappingProxyType[str, str]
    authority_effect: str = "None"

    def __init__(
        self,
        snapshot_id: str,
        raw_files: Mapping[str, bytes],
        file_hashes: Mapping[str, str] | None = None,
        authority_effect: str = "None",
    ) -> None:
        _validate_name(snapshot_id, "LegacyEstateSnapshotV1.snapshot_id")
        frozen_raw: dict[str, bytes] = {}
        canonical_paths: dict[str, str] = {}
        for path, raw in raw_files.items():
            if type(path) is not str or not path:
                raise TypeError("raw_files keys must be non-empty str paths")
            if type(raw) is not bytes:
                raise TypeError(f"raw_files[{path!r}] must be exact bytes")
            canonical_path = normalize_estate_path(path)
            previous = canonical_paths.get(canonical_path)
            if previous is not None:
                raise ValueError(
                    f"duplicate normalized estate path: {previous!r} and {path!r} -> {canonical_path!r}"
                )
            canonical_paths[canonical_path] = path
            frozen_raw[path] = raw
        object.__setattr__(self, "snapshot_id", snapshot_id)
        object.__setattr__(self, "raw_files", MappingProxyType(frozen_raw))
        computed = {
            k: f"sha256:{hashlib.sha256(v).hexdigest()}" for k, v in sorted(frozen_raw.items())
        }
        if file_hashes is not None:
            if set(file_hashes) != set(computed):
                raise ValueError("file_hashes keys must exactly match raw_files keys")
            for path, claimed in file_hashes.items():
                _validate_digest(claimed, f"file_hashes[{path!r}]")
                if claimed != computed[path]:
                    raise ValueError(f"file_hashes[{path!r}] does not match raw bytes")
        object.__setattr__(self, "file_hashes", MappingProxyType(computed))
        _validate_authority_none(authority_effect, "LegacyEstateSnapshotV1")
        object.__setattr__(self, "authority_effect", "None")
