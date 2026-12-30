"""Receipts for the export path (`aleph-export-ir`, export-ir-v2).

Stdout JSONL carries records; a receipt is a separate stderr record. A
basename is not a module identity unless the caller marks that identity
complete.  v2 (ALEPHIR_REFACTOR_002) adds `record_schema`, `extraction_mode`,
`artifact_digest_alg` (always ``sha256``; the v1 FNV digest is gone) and a
`provenance` block.  Consumers compare `schema` to `SCHEMA` and therefore
refuse a v1 receipt instead of reading its weaker digest as v2 authority.
"""
from __future__ import annotations

import hashlib
import json

SCHEMA = "aleph_ir.export_receipt/v2"
SCHEMA_V1 = "aleph_ir.export_receipt/v1"  # historical; not accepted as v2
RECORD_SCHEMA = "export-ir-v2"


def build_export_receipt(*, requested_artifact, artifact_bytes,
                         compiler_identity, module_identity,
                         module_identity_complete, records_emitted,
                         records_omitted, filtering_policy, truncation,
                         proof_body_policy, process_outcome,
                         records_omitted_known=True, extraction_mode="environment",
                         provenance=None):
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
        "record_schema": RECORD_SCHEMA,
        "artifact_digest": digest,
        "artifact_digest_alg": "sha256",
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
        "extraction_mode": extraction_mode,
        "provenance": provenance,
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
