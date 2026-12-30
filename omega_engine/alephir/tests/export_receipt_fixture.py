"""Complete `aleph_ir.export_receipt/v2` receipts for consumer unit tests.

Built from the files on disk exactly as the native exporter would describe
them (SHA-256 of every present shard), so tests of consumers exercise the
shared validator (`export_provenance.validate_receipt`) rather than bypass it.
"""
from __future__ import annotations

from pathlib import Path

from aleph_ir.domain.export_receipt import RECORD_SCHEMA, SCHEMA
from aleph_ir.infrastructure.export_provenance import SHARD_ROLES, sha256_file


def full_receipt(module, olean, *, proofs=False, compiler="4", records=1, **over):
    olean = Path(olean)
    arts = []
    for role in SHARD_ROLES:
        path = Path(str(olean) + role[len("olean"):])
        present = path.is_file()
        arts.append({"module": module, "role": role, "path": str(path), "exists": present,
                     "loaded": present, "sha256": sha256_file(path) if present else None,
                     "bytes": path.stat().st_size if present else None,
                     "hash_status": "hashed" if present else "absent"})
    receipt = {
        "kind": "export_receipt", "schema": SCHEMA, "record_schema": RECORD_SCHEMA,
        "module_identity": module, "module_identity_complete": True,
        "requested_artifact": str(olean), "compiler_identity": compiler,
        "records_emitted": records, "process_outcome": "emitted", "truncation": False,
        "filtering_policy": "skip-internal-and-private",
        "proof_body_policy": "included" if proofs else "omitted",
        "theorem_body_is_extracted_proof": proofs,
        "omitted_theorem_body_is_extracted_proof": False,
        "artifact_digest": sha256_file(olean), "artifact_digest_alg": "sha256",
        "extraction_mode": "environment",
        "provenance": {"hash_alg": "sha256", "toolchain": compiler, "exporter_mode": "native",
                       "artifacts": arts, "coverage": "requested-module-shards",
                       "environment_authenticated": False, "excluded": [],
                       "loaded_modules": [module], "loaded_module_count": 1},
    }
    receipt.update(over)
    return receipt
