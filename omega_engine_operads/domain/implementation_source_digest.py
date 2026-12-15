"""Pure versioned evidence framing. Source discovery and reads belong to adapters."""

import hashlib
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .implementation_source_error import ImplementationSourceError

SOURCE_POLICY = "oeop.implementation.sources.v1"


def implementation_source_digest(
    group: str, sources: tuple[tuple[str, bytes], ...]
) -> Result[str, ImplementationSourceError]:
    if type(group) is not str or not group or type(sources) is not tuple or not sources:
        return Err(
            ImplementationSourceError(
                "IMPLEMENTATION_SOURCES_INVALID", "A named nonempty source snapshot is required"
            )
        )
    previous = ""
    digest = hashlib.sha256(b"oeop.implementation.sources.v1\0")
    group_raw = group.encode("utf-8")
    digest.update(len(group_raw).to_bytes(8, "big"))
    digest.update(group_raw)
    for row in sources:
        if type(row) is not tuple or len(row) != 2:
            return Err(
                ImplementationSourceError(
                    "IMPLEMENTATION_SOURCES_INVALID", "Expected path/bytes pairs"
                )
            )
        name, raw = row
        if (
            type(name) is not str
            or not name
            or name <= previous
            or name.startswith("/")
            or "\\" in name
            or any(part in {"", ".", ".."} for part in name.split("/"))
            or type(raw) is not bytes
        ):
            return Err(
                ImplementationSourceError(
                    "IMPLEMENTATION_SOURCES_INVALID",
                    "Sources must be unique sorted relative paths and exact bytes",
                )
            )
        path = name.encode("utf-8")
        digest.update(len(path).to_bytes(8, "big"))
        digest.update(path)
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
        previous = name
    return Ok("sha256:" + digest.hexdigest())
