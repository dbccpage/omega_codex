"""Synthetic source bytes for document-control CLI tests, never production pins."""

import hashlib

from omega_engine.moscow.govt.infrastructure.swarm_control import (
    swarm_bootstrap_document_control as control,
)

SOURCE_BYTES = {
    path: f"synthetic source {index}\n".encode()
    for index, path in enumerate(control.SOURCE_SNAPSHOT_SHA256)
}
SOURCE_HASHES = {path: hashlib.sha256(data).hexdigest() for path, data in SOURCE_BYTES.items()}


if __name__ == "__main__":
    control.SOURCE_SNAPSHOT_SHA256 = SOURCE_HASHES
    raise SystemExit(control.main())
