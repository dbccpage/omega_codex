"""Retain every byte a modern or legacy native fixture receipt binds."""

import hashlib
import json

import pytest

from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    ARTIFACT_NAMES,
    LEGACY_ARTIFACT_NAMES,
    _validate_receipt_files,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.woland_fixture_runner import (
    NativeCouncilFixtureRunner,
)


def _bundle(folder, *, legacy):
    files = {"summary.json": b'{"status":"BOUNDED_RESIDUAL"}',
             "novella.md": b"Retained fixture narrative\n",
             "ddc.jsonl": b'{"step":"C"}\n', "open_obligations.jsonl": b""}
    receipt = {field: hashlib.sha256(files[name]).hexdigest() for field, name in (
        ("summary_sha256", "summary.json"), ("novella_sha256", "novella.md"),
        ("ddc_sha256", "ddc.jsonl"))}
    if legacy:
        files["dda_actions.jsonl"] = files["ddc.jsonl"]
        receipt["dda_actions_sha256"] = receipt["ddc_sha256"]
    files["receipt.json"] = json.dumps(receipt).encode()
    for name, data in files.items():
        (folder / name).write_bytes(data)
    return receipt, files


@pytest.mark.parametrize("legacy", [False, True])
def test_retained_bundle_validates_without_rewriting_its_receipt(tmp_path, legacy):
    receipt, files = _bundle(tmp_path, legacy=legacy)
    artifacts = NativeCouncilFixtureRunner._read_artifacts(tmp_path, 0)
    assert tuple(item.name for item in artifacts) == (LEGACY_ARTIFACT_NAMES if legacy else ARTIFACT_NAMES)
    assert {item.name: item.content for item in artifacts} == files
    _validate_receipt_files(receipt, {item.name: item for item in artifacts})
    assert (tmp_path / "receipt.json").read_bytes() == files["receipt.json"]


def test_a_changed_legacy_tape_cannot_be_hidden_by_retaining_only_the_ddc_tape(tmp_path):
    receipt, _ = _bundle(tmp_path, legacy=True)
    (tmp_path / "dda_actions.jsonl").write_bytes(b'{"step":"different"}\n')
    artifacts = NativeCouncilFixtureRunner._read_artifacts(tmp_path, 0)
    with pytest.raises(DomainInvariantError, match="FIXTURE_EVIDENCE_INVALID"):
        _validate_receipt_files(receipt, {item.name: item for item in artifacts})
