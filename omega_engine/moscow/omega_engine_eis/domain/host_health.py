"""In-process Authenticated Host Health Authority with HMAC-SHA256 and single-use nonces.

AuthorityEffect: None.
"""

from __future__ import annotations

import hmac
import json
import re
import secrets
from dataclasses import dataclass
from datetime import datetime, timezone

FORBIDDEN_DANGER_OBSERVERS: frozenset[str] = frozenset({
    "MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"
})

ALLOWED_STATUSES: frozenset[str] = frozenset({
    "HEALTHY", "UNHEALTHY", "UNVERIFIED", "UNAVAILABLE"
})

SHA256_HEX_REGEX = re.compile(r"^sha256:[0-9a-f]{64}$")
NONCE_HEX_REGEX = re.compile(r"^[0-9a-f]{32}$")


@dataclass(frozen=True, slots=True)
class HostHealthReceiptV1:
    """Authenticated Host Health Receipt."""

    observer_id: str
    status: str
    subject_id: str
    profile_digest: str
    timestamp: str
    authority_effect: str
    nonce: str
    mac: str

    def __post_init__(self) -> None:
        if not isinstance(self.observer_id, str) or not self.observer_id.strip():
            raise ValueError("observer_id must be non-empty string")
        folded = self.observer_id.strip().upper()
        if any(folded.startswith(f) for f in FORBIDDEN_DANGER_OBSERVERS):
            raise ValueError(f"observer_id {self.observer_id!r} cannot be a model observer")
        if self.status not in ALLOWED_STATUSES:
            raise ValueError(f"status must be one of {sorted(ALLOWED_STATUSES)}, got {self.status!r}")
        if not SHA256_HEX_REGEX.match(self.subject_id):
            raise ValueError(f"subject_id must match sha256:<64 hex chars>, got {self.subject_id!r}")
        if not SHA256_HEX_REGEX.match(self.profile_digest):
            raise ValueError(f"profile_digest must match sha256:<64 hex chars>, got {self.profile_digest!r}")
        if not NONCE_HEX_REGEX.match(self.nonce):
            raise ValueError(f"nonce must be 32 hex chars, got {self.nonce!r}")
        if not isinstance(self.mac, str) or len(self.mac) != 64:
            raise ValueError(f"mac must be 64-character hex string, got {self.mac!r}")


class HostHealthAuthority:
    """Authority for issuing and authenticating single-use host health receipts."""

    def __init__(self, key: bytes | None = None) -> None:
        self._key = key if key is not None else secrets.token_bytes(32)
        self._issued: set[str] = set()
        self._consumed: set[str] = set()

    def _canonical_payload(
        self,
        observer_id: str,
        status: str,
        subject_id: str,
        profile_digest: str,
        timestamp: str,
        authority_effect: str,
        nonce: str,
    ) -> bytes:
        fields = [observer_id, status, subject_id, profile_digest, timestamp, authority_effect, nonce]
        return json.dumps(fields, separators=(",", ":"), ensure_ascii=True).encode("ascii")

    def _compute_mac(
        self,
        observer_id: str,
        status: str,
        subject_id: str,
        profile_digest: str,
        timestamp: str,
        authority_effect: str,
        nonce: str,
    ) -> str:
        body = self._canonical_payload(
            observer_id, status, subject_id, profile_digest, timestamp, authority_effect, nonce
        )
        return hmac.new(self._key, body, "sha256").hexdigest()

    def issue(
        self,
        observer_id: str,
        status: str,
        subject_id: str,
        profile_digest: str,
        authority_effect: str = "None",
        timestamp: str | None = None,
    ) -> HostHealthReceiptV1:
        if timestamp is None:
            timestamp = datetime.now(timezone.utc).isoformat()
        nonce = secrets.token_hex(16)
        mac = self._compute_mac(
            observer_id, status, subject_id, profile_digest, timestamp, authority_effect, nonce
        )
        self._issued.add(nonce)
        return HostHealthReceiptV1(
            observer_id=observer_id,
            status=status,
            subject_id=subject_id,
            profile_digest=profile_digest,
            timestamp=timestamp,
            authority_effect=authority_effect,
            nonce=nonce,
            mac=mac,
        )

    def authenticate(self, receipt: HostHealthReceiptV1, *, consume: bool = True) -> bool:
        if not isinstance(receipt, HostHealthReceiptV1):
            return False

        if receipt.nonce not in self._issued:
            return False
        if receipt.nonce in self._consumed:
            return False

        expected_mac = self._compute_mac(
            receipt.observer_id,
            receipt.status,
            receipt.subject_id,
            receipt.profile_digest,
            receipt.timestamp,
            receipt.authority_effect,
            receipt.nonce,
        )
        if not hmac.compare_digest(receipt.mac, expected_mac):
            return False

        if consume:
            self._consumed.add(receipt.nonce)
        return True


__all__ = [
    "ALLOWED_STATUSES",
    "FORBIDDEN_DANGER_OBSERVERS",
    "HostHealthAuthority",
    "HostHealthReceiptV1",
]
