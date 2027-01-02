"""
packet_codec.py
===============

Unified Immutable Packet Codec and Sealing Kernel for Symbol Game envelopes.

AuthorityEffect: None. Finite cryptographic and deterministic verification only.
"""

from __future__ import annotations

import copy
import hashlib
import hmac
import unicodedata
from dataclasses import dataclass
from typing import Any, ClassVar, Mapping, Tuple

from omega_engine_pfp.domain.exceptions import SymbolGameValidationError
from omega_engine_pfp.domain.shared_kernel.canonical import canonical_bytes

_HMAC_DOMAIN_PREFIX: bytes = b"omega-packet-v2-mac:"


def _normalize_unicode(value: Any) -> Any:
    if isinstance(value, str):
        return unicodedata.normalize("NFC", value)
    if isinstance(value, Mapping):
        normalized: dict[Any, Any] = {}
        for key, item in value.items():
            normalized_key = _normalize_unicode(key)
            if normalized_key in normalized:
                raise SymbolGameValidationError(
                    "unicode normalization collapses two keys to "
                    f"{normalized_key!r}"
                )
            normalized[normalized_key] = _normalize_unicode(item)
        return normalized
    if isinstance(value, list):
        return [_normalize_unicode(item) for item in value]
    if isinstance(value, tuple):
        return tuple(_normalize_unicode(item) for item in value)
    return value


def _has_non_nfc_string(value: Any) -> bool:
    if isinstance(value, str):
        return not unicodedata.is_normalized("NFC", value)
    if isinstance(value, Mapping):
        return any(
            _has_non_nfc_string(k) or _has_non_nfc_string(v)
            for k, v in value.items()
        )
    if isinstance(value, (list, tuple)):
        return any(_has_non_nfc_string(item) for item in value)
    return False


def canonical_json_bytes(obj: Any) -> bytes:
    """Digest bytes from the domain canonical encoder.

    Unknown objects are refused. These are tagged canonical bytes, not RFC 8785.
    """
    return canonical_bytes(_normalize_unicode(obj))


def compute_sha256(data: bytes | str) -> str:
    """Computes pure SHA-256 hex digest."""
    b = data.encode("utf-8") if isinstance(data, str) else data
    return hashlib.sha256(b).hexdigest()


def compute_hmac_sha256(data: bytes | str, key: bytes | str) -> str:
    """Computes domain-separated HMAC-SHA256 hex digest."""
    key_bytes = key.encode("utf-8") if isinstance(key, str) else bytes(key)
    if not key_bytes:
        raise SymbolGameValidationError("HMAC key must be non-empty")
    body = data.encode("utf-8") if isinstance(data, str) else bytes(data)
    return hmac.new(key_bytes, _HMAC_DOMAIN_PREFIX + body, hashlib.sha256).hexdigest()


@dataclass(frozen=True, slots=True)
class PacketCodec:
    """Deep codec value object for sealing and verifying symbol game envelopes."""

    SCHEMA_VERSION: ClassVar[str] = "2.0.0"
    schema_version: str = "2.0.0"

    @classmethod
    def seal(
        cls,
        payload: Mapping[str, Any],
        packet_family: str,
        *,
        payload_schema: str | None = None,
        parent_id: str | None = None,
        carrier_id: str | None = None,
        hmac_key: bytes | str | None = None,
    ) -> dict[str, Any]:
        """Seals an arbitrary payload dictionary into a deterministic PacketEnvelopeV2 record."""
        normalized_payload = _normalize_unicode(copy.deepcopy(dict(payload)))
        payload_bytes = canonical_json_bytes(normalized_payload)
        payload_sha256 = compute_sha256(payload_bytes)

        envelope_data: dict[str, Any] = {
            "schema_version": cls.SCHEMA_VERSION,
            "packet_family": _normalize_unicode(packet_family),
            "payload_schema": _normalize_unicode(
                payload_schema or f"omega.symbol-game.{packet_family}.v1"
            ),
            "payload_sha256": payload_sha256,
            "payload": normalized_payload,
            "authority_effect": "None",
        }
        if parent_id is not None:
            envelope_data["parent_id"] = _normalize_unicode(parent_id)
        if carrier_id is not None:
            envelope_data["carrier_id"] = _normalize_unicode(carrier_id)

        envelope_bytes = canonical_json_bytes(envelope_data)
        envelope_data["envelope_sha256"] = compute_sha256(envelope_bytes)
        if hmac_key is not None:
            envelope_data["envelope_hmac_sha256"] = compute_hmac_sha256(
                envelope_bytes, hmac_key
            )
        return envelope_data

    @classmethod
    def verify(
        cls,
        envelope: Mapping[str, Any],
        *,
        hmac_key: bytes | str | None = None,
    ) -> Tuple[bool, str, str]:
        """Verifies envelope integrity, NFC string bijection, payload hash bijection, and authority invariants.

        Returns (is_valid, computed_payload_sha256, detail_message).
        """
        if "payload" not in envelope or "payload_sha256" not in envelope:
            raise SymbolGameValidationError(
                "Envelope missing required 'payload' or 'payload_sha256' fields"
            )

        payload = envelope["payload"]
        declared_sha = envelope["payload_sha256"]
        actual_bytes = canonical_json_bytes(payload)
        actual_sha = compute_sha256(actual_bytes)

        if _has_non_nfc_string(envelope):
            return (
                False,
                actual_sha,
                "Envelope contains non-NFC unicode string (stored strings must match hashed NFC form)",
            )

        if declared_sha != actual_sha:
            return (
                False,
                actual_sha,
                f"Payload SHA-256 mismatch: declared={declared_sha}, actual={actual_sha}",
            )

        if "authority_effect" not in envelope:
            return (
                False,
                actual_sha,
                "Missing authority_effect (must be 'None')",
            )
        authority = envelope["authority_effect"]
        if authority != "None":
            return (
                False,
                actual_sha,
                f"Prohibited authority effect: {authority} (must be 'None')",
            )

        declared_envelope_sha = envelope.get("envelope_sha256")
        unsigned = {
            key: value
            for key, value in envelope.items()
            if key not in ("envelope_sha256", "envelope_hmac_sha256")
        }
        unsigned_bytes = canonical_json_bytes(unsigned)
        recomputed_envelope_sha = compute_sha256(unsigned_bytes)
        if declared_envelope_sha != recomputed_envelope_sha:
            return (
                False,
                actual_sha,
                "Envelope SHA-256 mismatch: "
                f"declared={declared_envelope_sha}, actual={recomputed_envelope_sha}",
            )

        declared_hmac = envelope.get("envelope_hmac_sha256")
        if hmac_key is not None or declared_hmac is not None:
            if hmac_key is None:
                return (
                    False,
                    actual_sha,
                    "Missing HMAC key for keyed envelope",
                )
            if not isinstance(declared_hmac, str) or not declared_hmac:
                return (
                    False,
                    actual_sha,
                    "Envelope missing required 'envelope_hmac_sha256' for keyed verification",
                )
            recomputed_hmac = compute_hmac_sha256(unsigned_bytes, hmac_key)
            if not hmac.compare_digest(declared_hmac, recomputed_hmac):
                return (
                    False,
                    actual_sha,
                    "Envelope HMAC-SHA256 mismatch",
                )

        return (True, actual_sha, "OK")
