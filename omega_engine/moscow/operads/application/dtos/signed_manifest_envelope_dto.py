from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple


@dataclass(frozen=True, slots=True)
class SignedManifestEnvelopeDTO:
    manifest_id: str
    catalog_id: str
    epoch: int
    target_format: str
    content_digest: str
    signer_id: str
    signature_algorithm: str
    signature_hex: str
    payload: str
