"""Historical evidence is bound to Git objects, never working-tree substitutes."""
import hashlib
import subprocess
from pathlib import Path

import pytest

from omega_engine.moscow.symbol_game.infrastructure.level_engine import (
    EvidenceRefusal,
    LevelEngineEvidenceResolver,
)


def git(root, *arguments):
    return subprocess.check_output(["git", "-C", str(root), *arguments]).decode().strip()


@pytest.mark.parametrize("relative", ["receipt.bin", "nested/NULl-proof.txt"])
def test_historical_bytes_survive_working_file_deletion(tmp_path, relative):
    git(tmp_path, "init")
    git(tmp_path, "config", "user.name", "Evidence Fixture")
    git(tmp_path, "config", "user.email", "fixture@example.invalid")
    data = b"historical\\r\\nbytes\\x00".replace(b"\\r", b"\r").replace(b"\\n", b"\n").replace(b"\\x00", b"\0")
    target = tmp_path / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    git(tmp_path, "add", "--", relative)
    git(tmp_path, "commit", "-m", "Record fixture bytes")
    revision = git(tmp_path, "rev-parse", "HEAD")
    target.unlink()
    resolver = LevelEngineEvidenceResolver(tmp_path)
    assert resolver.read_bytes("v1", relative, revision, hashlib.sha256(data).hexdigest()) == data
    with pytest.raises(EvidenceRefusal) as error:
        resolver.read_bytes("v1", relative, revision, "0" * 64)
    assert error.value.code == "EVIDENCE_DIGEST_MISMATCH"
    with pytest.raises(EvidenceRefusal) as error:
        resolver.read_bytes("v1", relative, "0" * 40)
    assert error.value.code == "HISTORICAL_BYTES_UNAVAILABLE"


@pytest.mark.parametrize("path", [
    "", "../secret", "/absolute", "C:/absolute", "a/../secret", "a\\secret", "./a", "a//b",
    None, False, 1, b"manifest.json", Path("manifest.json"), [],
    "manifest\x00.json", "a/\x01b", "a\x1f", "a\x7f",
    "NUL", "nul.txt", "nested/COM9.log", "nested/lPt1", "COM\u00b9.bin", "LPT\u00b2",
    "CONIN$", "ConOut$.txt", "NUL .txt",
    "manifest.json.", "manifest.json ", "nested./manifest.json", "nested /manifest.json",
])
@pytest.mark.parametrize("version", ["v1", "v2"])
def test_noncanonical_paths_refused_before_io(tmp_path, monkeypatch, path, version):
    from omega_engine.moscow.symbol_game.infrastructure.level_engine import resolver

    def unexpected_io(*args, **kwargs):
        pytest.fail("Invalid resource paths must be refused before Git or package-resource I/O")

    monkeypatch.setattr(resolver.subprocess, "run", unexpected_io)
    monkeypatch.setattr(resolver.resources, "files", unexpected_io)
    reader = LevelEngineEvidenceResolver(tmp_path)
    with pytest.raises(EvidenceRefusal) as error:
        reader.read_bytes(version, path, "a" * 40 if version == "v1" else None)
    assert error.value.code == "EVIDENCE_PATH_INVALID"


def test_no_repository_has_no_historical_fallback():
    with pytest.raises(EvidenceRefusal) as error:
        LevelEngineEvidenceResolver().read_bytes("v1", "PINS.json", "0" * 40)
    assert error.value.code == "HISTORICAL_BYTES_UNAVAILABLE"


def test_v2_is_installed_resource_and_rejects_historical_revision():
    resolver = LevelEngineEvidenceResolver()
    assert b"omega.level-engine.resources.v2" in resolver.read_bytes("v2", "manifest.json")
    with pytest.raises(EvidenceRefusal) as error:
        resolver.read_bytes("v2", "manifest.json", "0" * 40)
    assert error.value.code == "EVIDENCE_VERSION_INVALID"
