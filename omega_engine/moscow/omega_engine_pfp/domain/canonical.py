"""Transitional delegator for Canonical domain serialization service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.canonical``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.canonical import (
    MAX_SAFE_INTEGER,
    CanonicalizationError,
    JcsError,
    canonical_bytes,
    canonical_json,
    canonical_unwire,
    canonical_wire,
    canonicalize_json_str,
    domain_digest,
    format_es_number,
    format_es_string,
    freeze,
    rfc8785_canonical_bytes,
    rfc8785_canonical_json,
    rfc8785_digest_sha256,
    thaw,
)

__all__ = [
    "MAX_SAFE_INTEGER",
    "CanonicalizationError",
    "JcsError",
    "canonical_bytes",
    "canonical_json",
    "canonical_unwire",
    "canonical_wire",
    "canonicalize_json_str",
    "domain_digest",
    "format_es_number",
    "format_es_string",
    "freeze",
    "rfc8785_canonical_bytes",
    "rfc8785_canonical_json",
    "rfc8785_digest_sha256",
    "thaw",
]
