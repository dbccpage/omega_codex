"""Receipts for the existing export path.

Stdout JSONL is unchanged. A receipt is a separate record. A basename
is not a module identity unless the caller marks that identity complete.
"""
from __future__ import annotations

import hashlib
import json

SCHEMA = "aleph_ir.export_receipt/v1"


def build_export_receipt(*, requested_artifact, artifact_bytes,
                         compiler_identity, module_identity,
                         module_identity_complete, records_emitted,
                         records_omitted, filtering_policy, truncation,
                         proof_body_policy, process_outcome,
                         records_omitted_known=True):
    if module_identity_complete and not module_identity:
        raise ValueError("complete module identity is missing")
    if not module_identity_complete:
        # The filename is a path fragment, not the module.
        module_identity = None
    if truncation:
        records_omitted = None
        records_omitted_known = False
    digest = None
    if artifact_bytes is not None:
        digest = hashlib.sha256(artifact_bytes).hexdigest()
    included = proof_body_policy == "included"
    return {
        "schema": SCHEMA,
        "kind": "export_receipt",
        "requested_artifact": requested_artifact,
        "artifact_digest": digest,
        "compiler_identity": compiler_identity,
        "module_identity": module_identity,
        "module_identity_complete": bool(module_identity_complete),
        "records_emitted": records_emitted,
        "records_omitted": records_omitted,
        "records_omitted_known": bool(records_omitted_known),
        "filtering_policy": filtering_policy,
        "truncation": bool(truncation),
        "proof_body_policy": proof_body_policy,
        "theorem_body_is_extracted_proof": included,
        "omitted_theorem_body_is_extracted_proof": False,
        "process_outcome": process_outcome,
    }


def parse_export_receipts(stderr_text):
    """JSON lines on stderr whose kind is ``export_receipt``.

    Non-JSON stderr noise is skipped.  A line that carries the
    export-receipt marker but does not parse as JSON is a truncated or
    malformed receipt: it must fail explicitly here, never be silently
    dropped (a dropped receipt otherwise surfaces downstream only as a
    misleading zero count).  EPIC000 A3 follow-up (b).
    """
    found = []
    for line in stderr_text.splitlines():
        text = line.strip()
        if not text:
            continue
        try:
            obj = json.loads(text)
        except json.JSONDecodeError:
            if text.startswith("{") and "export_receipt" in text:
                raise ValueError(
                    "truncated or malformed export receipt line in stderr"
                ) from None
            continue
        if isinstance(obj, dict) and obj.get("kind") == "export_receipt":
            found.append(obj)
    return found
