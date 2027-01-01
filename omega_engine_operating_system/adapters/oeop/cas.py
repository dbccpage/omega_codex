"""Content-addressed byte custody for OEWAS execution artifacts.

The store proves byte integrity only.  Schema admission and semantic
verification are deliberately performed by other components.
"""

from __future__ import annotations

import hashlib
import os
import re
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Final


CAS_DOMAIN: Final[bytes] = b"omega.oewas.cas.blob.v1\x00"
_DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")


class CasError(RuntimeError):
    """Fail-closed CAS custody error."""


def content_digest(payload: bytes) -> str:
    if type(payload) is not bytes:
        raise CasError("CAS payload must be exact bytes")
    return "sha256:" + hashlib.sha256(CAS_DOMAIN + payload).hexdigest()


@dataclass(frozen=True)
class StoredBlob:
    digest: str
    size: int

    def __post_init__(self) -> None:
        if type(self.digest) is not str or _DIGEST_RE.fullmatch(self.digest) is None:
            raise CasError("StoredBlob.digest must be a canonical sha256 digest")
        if type(self.size) is not int or self.size < 0:
            raise CasError("StoredBlob.size must be a non-negative exact integer")


class FileSystemCas:
    """Atomic filesystem CAS rooted in an explicitly supplied directory."""

    def __init__(self, root: Path) -> None:
        if not isinstance(root, Path):
            raise CasError("CAS root must be pathlib.Path")
        self._root = root.resolve()
        self._root.mkdir(parents=True, exist_ok=True)

    @property
    def root(self) -> Path:
        return self._root

    def _path_for(self, digest: str) -> Path:
        if type(digest) is not str or _DIGEST_RE.fullmatch(digest) is None:
            raise CasError("invalid CAS digest")
        hex_digest = digest.split(":", 1)[1]
        return self._root / hex_digest[:2] / (hex_digest[2:] + ".blob")

    def put(self, payload: bytes) -> StoredBlob:
        digest = content_digest(payload)
        destination = self._path_for(digest)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            existing = destination.read_bytes()
            if existing != payload or content_digest(existing) != digest:
                raise CasError("existing CAS object does not match its digest")
            return StoredBlob(digest=digest, size=len(payload))

        descriptor, temporary_name = tempfile.mkstemp(
            prefix=".oewas-cas-", suffix=".tmp", dir=str(destination.parent)
        )
        temporary = Path(temporary_name)
        try:
            with os.fdopen(descriptor, "wb") as stream:
                stream.write(payload)
                stream.flush()
                os.fsync(stream.fileno())
            try:
                os.replace(str(temporary), str(destination))
            except OSError as exc:
                if not destination.exists():
                    raise CasError("unable to commit CAS object") from exc
            committed = destination.read_bytes()
            if committed != payload or content_digest(committed) != digest:
                raise CasError("CAS commit verification failed")
        finally:
            if temporary.exists():
                temporary.unlink()
        return StoredBlob(digest=digest, size=len(payload))

    def get(self, digest: str) -> bytes:
        path = self._path_for(digest)
        if not path.is_file():
            raise CasError("CAS object is missing")
        payload = path.read_bytes()
        if content_digest(payload) != digest:
            raise CasError("CAS object failed digest replay")
        return payload

    def contains(self, digest: str) -> bool:
        try:
            self.get(digest)
        except CasError:
            return False
        return True


__all__ = ["CAS_DOMAIN", "CasError", "FileSystemCas", "StoredBlob", "content_digest"]
