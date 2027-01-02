"""Finite binary-triangle certificates on explicit candidate, relation and policy bytes."""

from __future__ import annotations

import hashlib
import json
import sys
from datetime import date
from pathlib import Path
from typing import Any, TypeGuard

CHECKER_ID = "woland.swarm.triangle.v1"
CERTIFICATE_SCHEMA = "omega.woland.triangle-certificate.v1"
MAX_INPUT_BYTES = 16 * 1024
MAX_CERTIFICATE_BYTES = 128 * 1024
_EDGES = ("AB", "BC", "AC")


class TriangleCertificateError(ValueError):
    """The supplied input or certificate cannot be read on these terms."""


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON member")
        result[key] = value
    return result


def _nonfinite(token: str) -> Any:
    raise ValueError(f"non-finite JSON number: {token}")


def _object(raw: bytes, label: str, limit: int = MAX_INPUT_BYTES) -> dict[str, Any]:
    if type(raw) is not bytes or len(raw) > limit:
        raise TriangleCertificateError(f"INVALID_{label}")
    try:
        value = json.loads(
            raw.decode("utf-8"), object_pairs_hook=_unique_object, parse_constant=_nonfinite
        )
    except (ValueError, RecursionError) as exc:
        raise TriangleCertificateError(f"INVALID_{label}") from exc
    if type(value) is not dict:
        raise TriangleCertificateError(f"INVALID_{label}")
    return value


def _identifiers(value: Any) -> TypeGuard[list[str]]:
    return (
        type(value) is list
        and all(type(item) is str and item and item == item.strip() for item in value)
        and len(set(value)) == len(value)
    )


def _read_policy(raw: bytes) -> dict[str, Any]:
    policy = _object(raw, "POLICY")
    version = policy.get("version")
    claims = policy.get("permitted_claims")
    if (
        type(version) is not str
        or not _identifiers(claims)
        or not set(claims) <= {"empty", "exists"}
        or not _identifiers(policy.get("residual_ids", []))
        or policy.keys() - {"version", "permitted_claims", "residual_ids"}
    ):
        raise TriangleCertificateError("INVALID_POLICY")
    try:
        parsed = date.fromisoformat(version)
    except ValueError as exc:
        raise TriangleCertificateError("INVALID_POLICY") from exc
    if parsed.isoformat() != version:
        raise TriangleCertificateError("INVALID_POLICY")
    return policy


def _read_candidate(raw: bytes) -> dict[str, Any]:
    candidate = _object(raw, "CANDIDATE")
    witness = candidate.get("witness")
    if (
        candidate.get("claim") not in ("empty", "exists")
        or candidate.keys() - {"claim", "witness", "success"}
        or ("success" in candidate and type(candidate["success"]) is not bool)
        or (
            "witness" in candidate
            and (type(witness) is not str or len(witness) != 3 or set(witness) - {"0", "1"})
        )
    ):
        raise TriangleCertificateError("INVALID_CANDIDATE")
    return candidate


def _rows(family: str) -> list[dict[str, Any]]:
    rows = []
    for index in range(8):
        assignment = f"{index:03b}"
        a, b, c = assignment[0], assignment[1], assignment[2]
        rows.append(
            {
                "assignment": assignment,
                "AB": a == b,
                "BC": b == c,
                "AC": a == c if family == "equality" else a != c,
            }
        )
    return rows


def evaluate_triangle(
    candidate_bytes: bytes, source_bytes: bytes, policy_bytes: bytes
) -> dict[str, Any]:
    """Check the frozen claim and classify any offered witness separately."""
    candidate = _read_candidate(candidate_bytes)
    source = _object(source_bytes, "SOURCE")
    family = source.get("family")
    if (
        source.keys() != {"family"}
        or type(family) is not str
        or not family
        or family != family.strip()
    ):
        raise TriangleCertificateError("INVALID_SOURCE")
    policy = _read_policy(policy_bytes)
    claim = candidate["claim"]
    witness = candidate.get("witness")

    rows: list[dict[str, Any]] = []
    sections: list[str] = []
    failed_edges: list[str] = []
    finding = "REFUSED"
    if family not in ("equality", "twist"):
        reason = "UNKNOWN_FAMILY"
    elif claim not in policy["permitted_claims"]:
        reason = "POLICY_CLAIM_NOT_PERMITTED"
    else:
        rows = _rows(family)
        for row in rows:
            if all(row[edge] for edge in _EDGES):
                sections.append(row["assignment"])
            if row["assignment"] == witness:
                failed_edges = [edge for edge in _EDGES if not row[edge]]
        if failed_edges:
            reason = "INVALID_WITNESS"
        else:
            holds = bool(sections) == (claim == "exists")
            finding = "VERIFIED_ON_TERMS" if holds else "REFUTED_ON_TERMS"
            if sections:
                reason = "SECTION_WITNESS" if holds else "SECTION_COUNTEREXAMPLE"
            else:
                reason = "EXHAUSTIVE_EMPTY"
    return {
        "schema_version": CERTIFICATE_SCHEMA,
        "authority_effect": "None",
        "candidate_sha256": hashlib.sha256(candidate_bytes).hexdigest(),
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "policy_sha256": hashlib.sha256(policy_bytes).hexdigest(),
        "policy_version": policy["version"],
        "family": family,
        "claim": claim,
        "witness": witness,
        "finding": finding,
        "reason": reason,
        "rows": rows,
        "sections": sections,
        "failed_edges": failed_edges,
        "residual_ids": policy.get("residual_ids", []),
    }


def validate_triangle_certificate(
    raw_stdout: bytes, candidate_bytes: bytes, source_bytes: bytes, policy_bytes: bytes
) -> dict[str, Any]:
    """Replay all certificate fields on the exact inputs bound at dispatch."""
    certificate = _object(raw_stdout, "CERTIFICATE", MAX_CERTIFICATE_BYTES)
    expected = evaluate_triangle(candidate_bytes, source_bytes, policy_bytes)
    if certificate.keys() != expected.keys():
        raise TriangleCertificateError("CERTIFICATE_FIELDS_MISMATCH")
    # Python equates True with 1. JSON serialization keeps their wire types distinct.
    try:
        for field, value in expected.items():
            if json.dumps(certificate[field], sort_keys=True) != json.dumps(value, sort_keys=True):
                raise TriangleCertificateError(f"CERTIFICATE_VALUE_MISMATCH:{field}")
    except RecursionError as exc:
        raise TriangleCertificateError("INVALID_CERTIFICATE") from exc
    return certificate


def main(argv: list[str] | None = None) -> int:
    paths = sys.argv[1:] if argv is None else argv
    if len(paths) != 3:
        print("usage: swarm_triangle.py candidate.json source.json policy.json", file=sys.stderr)
        return 2
    try:
        payloads = []
        for name in paths:
            with Path(name).open("rb") as stream:
                payloads.append(stream.read(MAX_INPUT_BYTES + 1))
        result = evaluate_triangle(*payloads)
    except (OSError, TriangleCertificateError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
