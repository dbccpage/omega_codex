"""Filesystem controls for retained candidate acknowledgments. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine.moscow.woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine.moscow.woland.use_cases.intelligence_digestion import transfer_custody
from omega_engine.moscow.woland.use_cases.intelligence_digestion.digestion_service import (
    IntelligenceDigestionService,
)
from omega_engine.moscow.woland.use_cases.intelligence_digestion.transfer_custody import (
    TransferCustodyError,
    validate_candidate_revision,
)

_ID = "ab_fixture_01234567"
_FINDING = "missing candidate witness"
_RUN = "run-current"
_SOURCE = "sha256:" + "a" * 64


@pytest.fixture
def candidate(tmp_path: Path) -> tuple[Path, Path, bytes]:
    root = tmp_path / "repo"
    path = root / "candidates" / f"{_ID}.json"
    path.parent.mkdir(parents=True)
    raw = (json.dumps({
        "antibody_id": _ID,
        "target_pattern": _FINDING,
        "pharmacy_status": "candidate",
        "authority_effect": "None",
        "source_run_id": _RUN,
        "source_task_id": f"digestion:{_SOURCE}",
    }, indent=2) + "\n").encode("utf-8")
    path.write_bytes(raw)
    return root, path, raw


def _validate(root: Path, path: Path, revisions: Path | None = None) -> tuple[str, str]:
    return validate_candidate_revision(
        root, path, revisions or root / "transfers/revisions",
        antibody_id=_ID, finding=_FINDING, run_id=_RUN, source_id=_SOURCE,
    )


def _directory_link(link: Path, target: Path) -> None:
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            check=True, capture_output=True, text=True,
        )
    else:
        link.symlink_to(target, target_is_directory=True)


def test_revision_preserves_exact_raw_bytes_and_is_idempotent(candidate) -> None:
    root, path, raw = candidate
    digest = hashlib.sha256(raw).hexdigest()
    expected = (f"sha256:{digest}", f"transfers/revisions/{digest}.json")

    assert _validate(root, path) == expected
    revision = root / expected[1]
    original_stat = revision.stat()
    assert revision.read_bytes() == raw
    assert _validate(root, path) == expected
    assert revision.read_bytes() == raw
    assert revision.stat().st_mtime_ns == original_stat.st_mtime_ns
    assert path.read_bytes() == raw
    assert list(revision.parent.iterdir()) == [revision]


def test_existing_revision_mismatch_is_refused_without_overwrite(candidate) -> None:
    root, path, raw = candidate
    revision = root / "transfers/revisions" / f"{hashlib.sha256(raw).hexdigest()}.json"
    revision.parent.mkdir(parents=True)
    revision.write_bytes(b"preserve conflicting evidence\n")

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_REVISION_MISMATCH"):
        _validate(root, path)

    assert revision.read_bytes() == b"preserve conflicting evidence\n"
    assert path.read_bytes() == raw


@pytest.mark.parametrize("destination", ["candidate", "revision"])
def test_same_bytes_through_directory_link_are_refused(candidate, destination: str) -> None:
    root, path, raw = candidate
    if destination == "candidate":
        linked = root / "linked-candidates"
        _directory_link(linked, path.parent)
        selected = linked / path.name
        revisions = root / "transfers/revisions"
    else:
        target = root / "revision-target"
        target.mkdir()
        (target / f"{hashlib.sha256(raw).hexdigest()}.json").write_bytes(raw)
        revisions = root / "linked-revisions"
        _directory_link(revisions, target)
        selected = path

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_PATH_REFUSED"):
        _validate(root, selected, revisions)

    assert path.read_bytes() == raw
    if destination == "revision":
        assert (target / f"{hashlib.sha256(raw).hexdigest()}.json").read_bytes() == raw
    else:
        assert not revisions.exists()


@pytest.mark.parametrize("destination", ["candidate", "revision"])
def test_same_bytes_through_file_symlink_are_refused(candidate, destination: str) -> None:
    root, path, raw = candidate
    selected = path
    if destination == "candidate":
        link = root / "candidate-link.json"
        selected = link
    else:
        link = root / "transfers/revisions" / f"{hashlib.sha256(raw).hexdigest()}.json"
        link.parent.mkdir(parents=True)
    try:
        link.symlink_to(path)
    except (NotImplementedError, OSError) as exc:
        pytest.skip(f"File symlinks unavailable: {type(exc).__name__}")

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_PATH_REFUSED"):
        _validate(root, selected)

    assert link.is_symlink()
    assert path.read_bytes() == raw


@pytest.mark.parametrize("destination", ["candidate", "revision"])
def test_outside_root_paths_are_refused(candidate, destination: str) -> None:
    root, path, raw = candidate
    outside = root.parent / "outside"
    outside.mkdir()
    selected, revisions = path, root / "transfers/revisions"
    if destination == "candidate":
        selected = outside / path.name
        selected.write_bytes(raw)
    else:
        revisions = outside

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_PATH_REFUSED"):
        _validate(root, selected, revisions)

    assert path.read_bytes() == raw
    assert not (root / "transfers").exists()
    if destination == "candidate":
        assert selected.read_bytes() == raw
    else:
        assert list(outside.iterdir()) == []


def test_redirected_repository_root_is_refused(candidate) -> None:
    root, path, raw = candidate
    redirected = root.parent / "redirected-root"
    _directory_link(redirected, root)

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_PATH_REFUSED"):
        _validate(redirected, redirected / path.relative_to(root))

    assert path.read_bytes() == raw
    assert not (root / "transfers").exists()


def test_candidate_must_be_regular_file(candidate) -> None:
    root, path, raw = candidate

    with pytest.raises(TransferCustodyError, match="TRANSFER_CUSTODY_REGULAR_FILE_REQUIRED"):
        _validate(root, path.parent)

    assert path.read_bytes() == raw
    assert not (root / "transfers").exists()


def _service(root: Path, path: Path, antibody_id: object = _ID) -> IntelligenceDigestionService:
    seeder = SimpleNamespace(
        farm_antibodies_from_defects=lambda *args, **kwargs: [
            SimpleNamespace(antibody_id=antibody_id, target_pattern=_FINDING)
        ],
        get_antibody_path=lambda identifier: path,
    )
    return IntelligenceDigestionService(root, seeder_factory=lambda _: seeder, native_support=DefaultNativeOperationPort())


def _transfers(service: IntelligenceDigestionService):
    return service._transfers_for_findings(
        findings=[_FINDING], run_id=_RUN, source_id=_SOURCE,
        manifest_sha256="sha256:" + "b" * 64,
    )


@pytest.mark.parametrize("fault", ["create", "fsync"])
def test_faulted_revision_persistence_produces_no_ack(candidate, monkeypatch, fault: str) -> None:
    root, path, raw = candidate
    service = _service(root, path)
    original_open = Path.open

    def fail_create(selected: Path, mode="r", *args, **kwargs):
        if mode == "xb":
            raise PermissionError("revision creation refused")
        return original_open(selected, mode, *args, **kwargs)

    def fail_sync(descriptor):
        raise OSError("revision sync refused")

    if fault == "create":
        monkeypatch.setattr(Path, "open", fail_create)
    else:
        monkeypatch.setattr(transfer_custody.os, "fsync", fail_sync)

    transfers, warnings = _transfers(service)

    assert transfers == {}
    assert len(warnings) == 1
    assert warnings[0].startswith("FINDING_DESTINATION_INVALID:")
    assert "TRANSFER_CUSTODY_IO_FAILED" in warnings[0]
    assert not list(service.transfer_root.glob("*.json"))
    assert path.read_bytes() == raw


@pytest.mark.parametrize("identifier", [None, 7, True])
def test_nonstring_antibody_identifier_is_refused_before_lookup(candidate, identifier) -> None:
    root, path, raw = candidate
    service = _service(root, path, identifier)

    def forbidden_lookup(*args):
        pytest.fail("invalid identifier reached filesystem lookup")

    service._candidate_file = forbidden_lookup
    transfers, warnings = _transfers(service)

    assert transfers == {}
    assert warnings == [f"FINDING_DESTINATION_MISSING:{_FINDING}"]
    assert path.read_bytes() == raw
    assert not service.transfer_root.exists()


def test_existing_revision_retry_requires_successful_file_sync(candidate, monkeypatch) -> None:
    root, path, raw = candidate
    service = _service(root, path)
    sync_calls = []

    def fail_sync(descriptor):
        sync_calls.append(descriptor)
        raise OSError("revision sync unavailable")

    with monkeypatch.context() as failure:
        failure.setattr(transfer_custody.os, "fsync", fail_sync)
        for _ in range(2):
            transfers, warnings = _transfers(service)
            assert transfers == {}
            assert "TRANSFER_CUSTODY_IO_FAILED" in warnings[0]
            assert not list(service.transfer_root.glob("*.json"))
        assert len(sync_calls) == 2
    revision = service.transfer_root / "revisions" / f"{hashlib.sha256(raw).hexdigest()}.json"
    assert revision.read_bytes() == raw
    retained_stat = revision.stat()
    transfers, warnings = _transfers(service)
    assert warnings == []
    assert transfers[_FINDING]["target_revision"] == "sha256:" + hashlib.sha256(raw).hexdigest()
    assert revision.read_bytes() == raw and path.read_bytes() == raw
    assert revision.stat().st_mtime_ns == retained_stat.st_mtime_ns


def test_lookup_exception_remains_pending_without_ack(candidate) -> None:
    root, path, raw = candidate
    service = _service(root, path)

    def failed_lookup(*args):
        raise RuntimeError("destination lookup failed")

    service._candidate_file = failed_lookup
    transfers, warnings = _transfers(service)

    assert transfers == {}
    assert warnings == [
        f"FINDING_DESTINATION_INVALID:{_FINDING}:RuntimeError:destination lookup failed"
    ]
    assert path.read_bytes() == raw
    assert not service.transfer_root.exists()
