"""Independent examples for the retained Woland triangle checker."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_woland.domain import swarm_triangle as triangle

W01_RECEIPT = (
    Path(__file__).resolve().parents[3]
    / "omega_engine_ppo/plans/sprints/w01/evidence/inventory_receipt.json"
)
POLICY = b'{"version":"2026-11-20","permitted_claims":["exists","empty"]}'
ASSIGNMENTS = ("000", "001", "010", "011", "100", "101", "110", "111")
# Read AB, BC, AC in that order. These tables are independent of the checker.
EDGE_TRUTHS = {
    "equality": ("111", "100", "001", "010", "010", "001", "100", "111"),
    "twist": ("110", "101", "000", "011", "011", "000", "101", "110"),
}


def encode(value: object) -> bytes:
    return json.dumps(value, separators=(",", ":")).encode("utf-8")


@pytest.mark.parametrize(
    ("family", "claim", "finding"),
    [
        ("equality", "exists", "VERIFIED_ON_TERMS"),
        ("equality", "empty", "REFUTED_ON_TERMS"),
        ("twist", "exists", "REFUTED_ON_TERMS"),
        ("twist", "empty", "VERIFIED_ON_TERMS"),
    ],
)
def test_all_four_claims_match_the_w01_inventory(family, claim, finding):
    frozen = json.loads(W01_RECEIPT.read_bytes())["correspondence"]["fixtures"][family]
    candidate = encode({"claim": claim})
    source = encode({"family": family})
    result = triangle.evaluate_triangle(candidate, source, POLICY)
    assert result["authority_effect"] == "None"
    assert result["schema_version"] == "omega.woland.triangle-certificate.v1"
    assert (result["family"], result["claim"], result["finding"]) == (family, claim, finding)
    assert result["witness"] is None
    assert result["sections"] == frozen["sections"]
    assert len(result["rows"]) == frozen["assignments_checked"]
    for row, bits, truth in zip(result["rows"], ASSIGNMENTS, EDGE_TRUTHS[family], strict=True):
        assert set(row) == {"assignment", "AB", "BC", "AC"}
        assert row["assignment"] == bits
        for edge, expected in zip(("AB", "BC", "AC"), truth, strict=True):
            assert row[edge] is (expected == "1")
    assert result["failed_edges"] == result["residual_ids"] == []
    assert result["candidate_sha256"] == hashlib.sha256(candidate).hexdigest()
    assert result["source_sha256"] == hashlib.sha256(source).hexdigest()
    assert result["policy_sha256"] == hashlib.sha256(POLICY).hexdigest()


def independent_certificate():
    candidate = b'{"claim":"empty"}'
    source = b'{"family":"equality"}'
    rows = [
        {"assignment": bits, "AB": ab == "1", "BC": bc == "1", "AC": ac == "1"}
        for bits, (ab, bc, ac) in zip(ASSIGNMENTS, EDGE_TRUTHS["equality"], strict=True)
    ]
    cert = {
        "schema_version": "omega.woland.triangle-certificate.v1",
        "authority_effect": "None",
        "candidate_sha256": hashlib.sha256(candidate).hexdigest(),
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "policy_sha256": hashlib.sha256(POLICY).hexdigest(),
        "policy_version": "2026-11-20",
        "family": "equality",
        "claim": "empty",
        "witness": None,
        "finding": "REFUTED_ON_TERMS",
        "reason": "SECTION_COUNTEREXAMPLE",
        "rows": rows,
        "sections": ["000", "111"],
        "failed_edges": [],
        "residual_ids": [],
    }
    return cert, (candidate, source, POLICY)


def test_validates_independently_authored_certificate():
    cert, inputs = independent_certificate()
    assert triangle.validate_triangle_certificate(encode(cert), *inputs) == cert
    pretty = json.dumps(cert, indent=2).encode() + b"\n"
    assert triangle.validate_triangle_certificate(pretty, *inputs) == cert


@pytest.mark.parametrize(
    ("path", "replacement"),
    [
        (("rows", 0, "AB"), 1),
        (("rows", 1, "BC"), 0),
        (("rows", 1, "BC"), True),
        (("rows", 6, "assignment"), "111"),
        (("sections", 0), "001"),
        (("candidate_sha256",), "0" * 64),
        (("policy_version",), "2026-11-21"),
        (("finding",), "VERIFIED_ON_TERMS"),
        (("reason",), "SECTION_WITNESS"),
        (("authority_effect",), "Grant"),
        (("residual_ids",), ["invented"]),
    ],
)
def test_rejects_wrong_value_or_json_type_in_certificate(path, replacement):
    cert, inputs = independent_certificate()
    parent = cert
    for element in path[:-1]:
        parent = parent[element]
    parent[path[-1]] = replacement
    with pytest.raises(triangle.TriangleCertificateError):
        triangle.validate_triangle_certificate(encode(cert), *inputs)


@pytest.mark.parametrize(
    "damage", ["missing-row", "missing-field", "extra", "duplicate", "invalid-json"]
)
def test_rejects_incomplete_or_ambiguous_certificates(damage):
    cert, inputs = independent_certificate()
    if damage == "missing-row":
        cert["rows"].pop()
    elif damage == "missing-field":
        del cert["authority_effect"]
    elif damage == "extra":
        cert["provider_success"] = True
    raw = encode(cert)
    if damage == "duplicate":
        raw = raw.replace(b'"AB":true', b'"AB":true,"AB":true', 1)
    elif damage == "invalid-json":
        raw = raw[:-1]
    with pytest.raises(triangle.TriangleCertificateError):
        triangle.validate_triangle_certificate(raw, *inputs)


def test_fresh_inputs_bind_their_exact_bytes():
    cert, inputs = independent_certificate()
    for changed in range(3):
        fresh = list(inputs)
        fresh[changed] += b"\n"
        with pytest.raises(triangle.TriangleCertificateError):
            triangle.validate_triangle_certificate(encode(cert), *fresh)


def test_bad_offered_witness_keeps_the_w01_existence_result():
    source = b'{"family":"equality"}'
    w01 = json.loads(W01_RECEIPT.read_bytes())["correspondence"]["fixtures"]["equality"]
    for submitted in (True, False):
        bad = triangle.evaluate_triangle(
            encode({"claim": "exists", "witness": "001", "success": submitted}), source, POLICY
        )
        assert bad["finding"] == "REFUSED"
        assert bad["reason"] == "INVALID_WITNESS"
        assert bad["failed_edges"] == w01["rejected_witness"]["failed_pairs"]
        assert bad["sections"] == w01["sections"]
        assert len(bad["rows"]) == 8
    valid = triangle.evaluate_triangle(
        encode({"claim": "exists", "witness": "111", "success": False}), source, POLICY
    )
    assert (valid["finding"], valid["witness"], valid["failed_edges"]) == (
        "VERIFIED_ON_TERMS",
        "111",
        [],
    )


def test_refused_family_and_policy_do_no_relation_checks():
    candidate = b'{"claim":"empty"}'
    accepted = triangle.evaluate_triangle(candidate, b'{"family":"equality"}', POLICY)
    assert accepted["finding"] == "REFUTED_ON_TERMS"
    dated = b'{"version":"2026-11-21","permitted_claims":["exists"]}'
    for source, policy, reason in [
        (b'{"family":"solvable_path"}', POLICY, "UNKNOWN_FAMILY"),
        (b'{"family":"equality"}', dated, "POLICY_CLAIM_NOT_PERMITTED"),
    ]:
        refused = triangle.evaluate_triangle(candidate, source, policy)
        assert (refused["finding"], refused["reason"]) == ("REFUSED", reason)
        assert refused["rows"] == refused["sections"] == refused["failed_edges"] == []
        assert refused["authority_effect"] == "None"


def test_checked_policy_residuals_roundtrip_in_their_original_order():
    residuals = ["edge:BC", "edge:AC"]
    policy = encode(
        {"version": "2026-11-20", "permitted_claims": ["exists"], "residual_ids": residuals}
    )
    inputs = (b'{"claim":"exists"}', b'{"family":"equality"}', policy)
    result = triangle.evaluate_triangle(*inputs)
    assert result["residual_ids"] == residuals
    assert result["finding"] == "VERIFIED_ON_TERMS"
    assert (
        triangle.validate_triangle_certificate(encode(result), *inputs)["residual_ids"] == residuals
    )


@pytest.mark.parametrize(
    ("index", "bad"),
    [
        (0, b'{"claim":"empty","claim":"exists"}'),
        (0, b'{"claim":"exists","success":1}'),
        (0, b'{"claim":"exists","residual_ids":["injected"]}'),
        (0, b'{"claim":"exists","witness":[0,0,1]}'),
        (0, b'{"claim":"exists","witness":null}'),
        (0, b'{"claim":"exists","witness":"0111"}'),
        (1, b'{"family":true}'),
        (1, b'{"family":"twist","ac_equal":true}'),
        (2, b'{"version":"2026-11-20","permitted_claims":["empty","empty"]}'),
        (2, b'{"version":"2026-11-20","permitted_claims":[true]}'),
        (2, b'{"version":"2026-02-30","permitted_claims":[]}'),
        (2, b'{"version":"20261120","permitted_claims":[]}'),
        (2, b'{"version":"2026-11-20","permitted_claims":[],"residual_ids":["r","r"]}'),
        (2, b'{"version":"2026-11-20","permitted_claims":[],"residual_ids":[NaN]}'),
        (2, b'{"version":"2026-11-20","permitted_claims":[],"authority_effect":"Grant"}'),
    ],
)
def test_rejects_malformed_frozen_inputs(index, bad):
    inputs = [b'{"claim":"empty"}', b'{"family":"twist"}', POLICY]
    inputs[index] = bad
    with pytest.raises(triangle.TriangleCertificateError):
        triangle.evaluate_triangle(*inputs)


def test_standalone_checker_exits_zero_on_refutation_and_limits_inputs(tmp_path):
    command = [sys.executable, "-B", triangle.__file__]
    cert, inputs = independent_certificate()
    paths = [tmp_path / f"{name}.json" for name in ("candidate", "source", "policy")]
    for filename, content in zip(paths, inputs, strict=True):
        filename.write_bytes(content)
    valid = subprocess.run(
        [*command, *map(str, paths)], capture_output=True, timeout=15, check=False
    )
    assert valid.returncode == 0, valid.stderr
    assert triangle.validate_triangle_certificate(valid.stdout, *inputs) == cert
    paths[0].write_bytes(inputs[0] + b" " * triangle.MAX_INPUT_BYTES)
    invalid = subprocess.run(
        [*command, *map(str, paths)], capture_output=True, timeout=15, check=False
    )
    assert invalid.returncode == 2
    assert invalid.stdout == b""
    assert b"INVALID_CANDIDATE" in invalid.stderr
