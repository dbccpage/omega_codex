"""Custody includes every extracted implementation, not only facade source."""

import json
import os
from pathlib import Path

import pytest

from omega_engine.moscow.operads.domain.implementation_source_digest import implementation_source_digest
from omega_engine.moscow.operads.infrastructure.file_implementation_sources import (
    FileImplementationSources,
)
from omega_engine.moscow.operads.infrastructure.generate_implementation_source_manifest import manifest_for

ROOT = Path(__file__).resolve().parents[5]


def test_active_manifest_matches_owning_generator():
    manifest = ROOT / "omega_engine_operads/contracts/implementation_sources_v1.json"
    assert json.loads(manifest.read_bytes()) == manifest_for(ROOT)


def test_active_binding_matches_current_implementation_and_generated_bytes():
    import hashlib
    from omega_engine.moscow.operads.infrastructure.typed_contract_compiler import compile_typed_contracts

    binding = json.loads(
        (ROOT / "omega_engine_operads/contracts/implementation_binding_v1.json").read_bytes()
    )
    assert (
        binding["implementation_digest"]
        == FileImplementationSources(ROOT).digest("antiskill").unwrap()
    )
    bundle = compile_typed_contracts(ROOT)
    assert binding["contracts_digest"] == bundle.contracts_digest
    assert binding["evaluation"]["outcome"] == "COMPUTED_PASS"
    for name, raw in bundle.packages:
        assert (ROOT / "omega_engine_operads/skills" / name / "SKILL.md").read_bytes() == raw
        assert binding["packages"][name] == hashlib.sha256(raw).hexdigest()


def test_every_covered_predicate_evaluator_and_helper_changes_the_digest():
    rows = FileImplementationSources(ROOT).read_group("antiskill").unwrap()
    assert len(rows) > 10
    assert any(name.endswith("predicate_expression_v1.py") for name, _ in rows)
    assert any(name.endswith("predicate_atom_v1.py") for name, _ in rows)
    baseline = implementation_source_digest("antiskill", rows).unwrap()
    for index, (name, raw) in enumerate(rows):
        changed = rows[:index] + ((name, raw + b"\n# mutation control\n"),) + rows[index + 1 :]
        assert implementation_source_digest("antiskill", changed).unwrap() != baseline, name
    assert implementation_source_digest("antiskill", rows[::-1]).is_err


def test_digest_names_and_byte_frames_are_unambiguous():
    a = implementation_source_digest("g", (("a.py", b"b\0c"),)).unwrap()
    b = implementation_source_digest("g", (("ab.py", b"\0c"),)).unwrap()
    assert a != b
    assert implementation_source_digest("g", (("../escape", b""),)).is_err
    assert implementation_source_digest("g", (("a.py", b""), ("a.py", b""))).is_err


def _minimal_manifest(root, raw=None):
    manifest = root / "omega_engine_operads/contracts/implementation_sources_v1.json"
    manifest.parent.mkdir(parents=True)
    manifest.write_bytes(
        raw or b'{"schema_version":"oeop.implementation.sources.v1","groups":{"g":["a.py"]}}'
    )
    (root / "a.py").write_bytes(b"value = 1\n")
    return manifest


def test_manifest_and_sources_reject_hard_links_and_duplicate_keys(tmp_path):
    manifest = _minimal_manifest(tmp_path)
    assert FileImplementationSources(tmp_path).read_group("g").is_ok
    alias = tmp_path / "manifest-alias"
    os.link(manifest, alias)
    assert (
        FileImplementationSources(tmp_path).read_group("g").error.code
        == "IMPLEMENTATION_SOURCE_ALIAS"
    )
    alias.unlink()
    os.link(tmp_path / "a.py", tmp_path / "source-alias")
    assert (
        FileImplementationSources(tmp_path).read_group("g").error.code
        == "IMPLEMENTATION_SOURCE_ALIAS"
    )
    (tmp_path / "source-alias").unlink()
    manifest.write_bytes(
        b'{"schema_version":"oeop.implementation.sources.v1","groups":{"g":["a.py"],"g":["b.py"]}}'
    )
    assert (
        FileImplementationSources(tmp_path).read_group("g").error.code
        == "IMPLEMENTATION_MANIFEST_INVALID"
    )


def test_source_read_refuses_growth_after_open(tmp_path, monkeypatch):
    from omega_engine.moscow.operads.infrastructure import confined_source_reader as reader

    _minimal_manifest(tmp_path)
    original_read = reader.os.read
    changed = False

    def growing_read(descriptor, size):
        nonlocal changed
        if not changed:
            changed = True
            with (tmp_path / "a.py").open("ab") as output:
                output.write(b"x" * 32)
        return original_read(descriptor, size)

    monkeypatch.setattr(reader.os, "read", growing_read)
    with pytest.raises(Exception) as caught:
        reader.read_confined(tmp_path, "a.py", 16)
    assert caught.value.code == "IMPLEMENTATION_SOURCE_CHANGED"
