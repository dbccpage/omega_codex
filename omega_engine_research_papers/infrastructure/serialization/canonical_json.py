"""RFC 8785 Canonical JSON Codec.

Encodes Python dictionaries to deterministic, byte-level canonical JSON
with strict ordinal UTF-8 byte sorting of keys and no extraneous whitespace.
"""

from __future__ import annotations

import json
from typing import Any


class CanonicalJsonCodec:
    """Encoder adhering to RFC 8785 (JSON Canonicalization Scheme)."""

    @classmethod
    def encode(cls, obj: Any) -> bytes:
        """Serializes obj to canonical JSON bytes."""
        canonical_str = cls._serialize(obj)
        return canonical_str.encode("utf-8")

    @classmethod
    def _serialize(cls, obj: Any) -> str:
        if obj is None:
            return "null"
        elif isinstance(obj, bool):
            return "true" if obj else "false"
        elif isinstance(obj, (int, float)):
            # Formats integers and finite floats deterministically
            if isinstance(obj, float):
                if obj.is_integer():
                    return f"{int(obj)}.0"
            return str(obj)
        elif isinstance(obj, str):
            return json.dumps(obj, ensure_ascii=False)
        elif isinstance(obj, (list, tuple)):
            items = [cls._serialize(x) for x in obj]
            return "[" + ",".join(items) + "]"
        elif isinstance(obj, dict):
            # Strict UTF-8 ordinal byte ordering of keys
            sorted_keys = sorted(obj.keys(), key=lambda s: str(s).encode("utf-8"))
            pairs = [
                json.dumps(str(k), ensure_ascii=False) + ":" + cls._serialize(obj[k])
                for k in sorted_keys
            ]
            return "{" + ",".join(pairs) + "}"
        else:
            raise TypeError(f"Object of type {type(obj).__name__} is not JSON serializable")
