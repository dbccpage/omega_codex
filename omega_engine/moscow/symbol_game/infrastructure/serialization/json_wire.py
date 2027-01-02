"""JSON wire serialization and deserialization adapter for Symbol Game packets."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any, Mapping

from ...domain.aggregates.prompt_artifact import PromptArtifactV1
from ...domain.entities.packet_envelope import PACKET_SCHEMA, PacketEnvelopeV2
from ...domain.exceptions import PacketSchemaError
from ...domain.shared_kernel.byte_payload import BytePayload
from ...domain.shared_kernel.canonical import CanonicalizationError
from ...domain.validation import _fail, _require_exact_dict, _require_stable_id

ENVELOPE_SCHEMA_V2: str = PACKET_SCHEMA


def serialize_envelope_v2(envelope: PacketEnvelopeV2) -> str:
    """Serialize the current domain wire shape as sorted, indented JSON."""
    return json.dumps(envelope.to_dict(), sort_keys=True, indent=2)


def deserialize_envelope_v2(raw_json: str) -> PacketEnvelopeV2:
    """Deserializes raw JSON into a validated PacketEnvelopeV2."""
    payload_vo = BytePayload.from_str(raw_json)
    try:
        data = json.loads(payload_vo.as_str())
    except json.JSONDecodeError as exc:
        raise PacketSchemaError(f"Invalid JSON envelope: {exc}") from exc

    return PacketEnvelopeV2.from_dict(data)


def serialize_prompt_artifact(artifact: PromptArtifactV1) -> str:
    """Serializes PromptArtifactV1 to JSON."""
    return json.dumps(artifact.to_dict(), sort_keys=True, indent=2)


def deserialize_prompt_artifact(raw_json: str) -> PromptArtifactV1:
    """Deserializes JSON to PromptArtifactV1."""
    payload_vo = BytePayload.from_str(raw_json)
    try:
        data = json.loads(payload_vo.as_str())
    except json.JSONDecodeError as exc:
        raise PacketSchemaError(f"Invalid JSON prompt artifact: {exc}") from exc
    return PromptArtifactV1.from_dict(data)


_FILE_STEM = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.-]*$")


def canonical_json_artifact_bytes(value: Mapping[str, Any]) -> bytes:
    """Encode a primitive artifact deterministically for content addressing."""
    primitive = _require_exact_dict(value, "JSON artifact")
    return (
        json.dumps(
            primitive,
            ensure_ascii=False,
            allow_nan=False,
            separators=(",", ":"),
            sort_keys=True,
        )
        + "\n"
    ).encode("utf-8")


def write_content_addressed_json(
    directory: str | Path,
    artifact_kind: str,
    value: Mapping[str, Any],
) -> Path:
    """Write immutable ``<kind>_<sha256>.json`` content, reusing exact matches."""
    artifact_kind = _require_stable_id(artifact_kind, "artifact_kind")
    if _FILE_STEM.fullmatch(artifact_kind) is None:
        _fail("artifact_kind must be a portable filename stem")
    content = canonical_json_artifact_bytes(value)
    digest = hashlib.sha256(content).hexdigest()
    output_dir = Path(directory)
    output_dir.mkdir(parents=True, exist_ok=True)
    output_path = output_dir / f"{artifact_kind}_{digest}.json"
    try:
        with output_path.open("xb") as stream:
            stream.write(content)
    except FileExistsError:
        if output_path.read_bytes() != content:
            raise CanonicalizationError(
                "content-addressed artifact path contains different bytes"
            )
    return output_path


__all__ = [
    "ENVELOPE_SCHEMA_V2",
    "canonical_json_artifact_bytes",
    "deserialize_envelope_v2",
    "deserialize_prompt_artifact",
    "serialize_envelope_v2",
    "serialize_prompt_artifact",
    "write_content_addressed_json",
]

