from __future__ import annotations

from enum import Enum


class ArtifactVerificationStatus(str, Enum):
    """Explicit artifact custody status."""

    VERIFIED = "VERIFIED"
    ABSENT = "ABSENT"
    HASH_MISMATCH = "HASH_MISMATCH"
    PERMISSION_DENIED = "PERMISSION_DENIED"
