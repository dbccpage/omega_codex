"""Hermetic self-tests for `audit_lib.yaml_fastload`."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from audit_lib.yaml_fastload import (
    StructuredParseError,
    UTF8_BOM,
    batch_load_structured,
    batch_sha256,
    load_strict_json_object_bytes,
    load_structured_bytes,
    load_structured_file,
    parse_structured_text,
)


@pytest.mark.selftest
def test_self_fastload_json_and_yaml_paths(tmp_path: Path) -> None:
    json_file = tmp_path / "sample.contract.score.yaml"
    json_file.write_text('{"schema_version": "tfqm.contract-score.v1", "ok": true}\n', encoding="utf-8")
    yaml_file = tmp_path / "sample.yaml"
    yaml_file.write_text('schema_version: "1.0"\nitems:\n  - alpha\n  - beta\n', encoding="utf-8")

    assert load_structured_file(json_file)["ok"] is True
    assert load_structured_file(yaml_file)["items"] == ["alpha", "beta"]


@pytest.mark.selftest
def test_self_fastload_rejects_unquoted_pipe_and_accepts_quoted_pipe() -> None:
    unquoted = b"rule: |x| <= 1\n"
    with pytest.raises(StructuredParseError, match="malformed YAML"):
        load_structured_bytes(unquoted, source_name="unquoted.yaml")

    quoted = b'rule: "|x| <= 1"\n'
    parsed = load_structured_bytes(quoted, source_name="quoted.yaml")
    assert parsed == {"rule": "|x| <= 1"}


@pytest.mark.selftest
def test_self_fastload_rejects_utf8_bom() -> None:
    bom_payload = UTF8_BOM + b'{"a": 1}\n'
    with pytest.raises(StructuredParseError, match="UTF-8 BOM"):
        load_structured_bytes(bom_payload, source_name="bom.yaml", reject_bom=True)


@pytest.mark.selftest
def test_self_fastload_rejects_malformed_json() -> None:
    with pytest.raises(StructuredParseError, match="malformed JSON"):
        load_structured_bytes(b'{"a": 1,,}', source_name="bad.json")


@pytest.mark.selftest
@pytest.mark.parametrize("token", ["NaN", "Infinity", "-Infinity"])
def test_self_fastload_rejects_non_finite_json_constants_and_outer_yaml(token: str) -> None:
    payload = f'{{"val": {token}}}\n'.encode("utf-8")
    with pytest.raises(StructuredParseError, match="non-finite JSON constant"):
        load_structured_bytes(payload, source_name="nonfinite.json")
    with pytest.raises(StructuredParseError, match="non-finite JSON constant"):
        load_strict_json_object_bytes(payload, source_name="nonfinite.json")
    with pytest.raises(StructuredParseError, match="non-finite JSON constant"):
        parse_structured_text(f'# comment\n{{"val": {token}}}\n', source_name="nonfinite_raw")

    with pytest.raises(StructuredParseError, match="must be outer JSON object"):
        load_strict_json_object_bytes(b"schema_version: tfqm.contract-score.v1\n", source_name="yaml.yaml")


@pytest.mark.selftest
def test_self_parse_structured_text_handles_hash_prefix_and_legacy_yaml() -> None:
    commented = "# comment\n\n{\"schema_version\": \"2.0.0\"}\n"
    assert parse_structured_text(commented) == {"schema_version": "2.0.0"}
    legacy = "schema_id: finite-qm.code-companion.v1\ngates:\n  G1:\n    grade: null\n"
    assert parse_structured_text(legacy)["schema_id"] == "finite-qm.code-companion.v1"


@pytest.mark.selftest
def test_self_batch_load_and_sha256(tmp_path: Path) -> None:
    p1 = tmp_path / "a.json"
    p2 = tmp_path / "b.yaml"
    p1.write_text(json.dumps({"n": 1}), encoding="utf-8")
    p2.write_text("n: 2\n", encoding="utf-8")

    loaded = batch_load_structured([p1, p2], max_workers=2)
    hashes = batch_sha256([p1, p2], max_workers=2)
    assert loaded[p1] == {"n": 1}
    assert loaded[p2] == {"n": 2}
    assert len(hashes[p1]) == 64 and len(hashes[p2]) == 64 and hashes[p1] != hashes[p2]


@pytest.mark.selftest
@pytest.mark.parametrize(
    ("raw_bytes", "match_text"),
    [
        (b"a: 1\na: 2\n", "duplicate mapping key"),
        (b"nested:\n  [1, 2]: x\n", "non-scalar mapping key"),
        (b"val: .nan\n", "non-finite YAML float"),
        (b"val: .inf\n", "non-finite YAML float"),
        (b"val: -.inf\n", "non-finite YAML float"),
        (b'{"a": 1, "a": 2}\n', "duplicate JSON key"),
    ],
    ids=["yaml_dup_key", "yaml_non_scalar_key", "yaml_nan", "yaml_inf", "yaml_ninf", "json_dup_key"],
)
def test_self_fastload_strict_rejects_dup_keys_non_scalar_keys_and_non_finite_yaml(
    raw_bytes: bytes,
    match_text: str,
) -> None:
    with pytest.raises(StructuredParseError, match=match_text):
        load_structured_bytes(raw_bytes, source_name="poison_strict.yaml")


@pytest.mark.selftest
@pytest.mark.parametrize("token", ["1e999", "-1e999"])
def test_self_fastload_rejects_non_finite_json_float_overflow(token: str) -> None:
    payload = f'{{"v": {token}}}\n'.encode("utf-8")
    with pytest.raises(StructuredParseError, match="non-finite JSON float overflow"):
        load_structured_bytes(payload, source_name="overflow.json")
    with pytest.raises(StructuredParseError, match="non-finite JSON float overflow"):
        load_strict_json_object_bytes(payload, source_name="overflow.json")
    with pytest.raises(StructuredParseError, match="non-finite JSON float overflow"):
        parse_structured_text(f'# comment\n{{"v": {token}}}\n', source_name="overflow_raw")
