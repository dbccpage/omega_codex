"""The historical receiving-side path delegates to the versioned evidence reader."""
from pathlib import Path
import subprocess

from omega_engine.moscow.symbol_game.infrastructure.reach.pins import GitResolver
from omega_engine.moscow.symbol_game.infrastructure.level_engine import EvidenceRefusal


def test_git_resolver_uses_v1_and_preserves_clone_then_host_fallback(tmp_path, monkeypatch):
    from omega_engine.moscow.symbol_game.infrastructure.reach import pins
    calls = []
    class Reader:
        def __init__(self, repository):
            self.repository = repository
        def read_bytes(self, version, path, *, revision):
            calls.append((self.repository, version, path, revision))
            if self.repository.name == "clone":
                raise EvidenceRefusal("HISTORICAL_BYTES_UNAVAILABLE", "absent")
            return b"recorded bytes"
    monkeypatch.setattr(pins, "LevelEngineEvidenceResolver", Reader)
    resolver = GitResolver({"carrier": tmp_path / "clone"}, {"carrier": tmp_path / "host"})
    assert resolver.read("carrier", "a" * 40, "record.json") == b"recorded bytes"
    assert calls == [(tmp_path / name, "v1", "record.json", "a" * 40) for name in ("clone", "host")]
    assert resolver.read("unknown", "a" * 40, "record.json") is None


def test_git_resolver_reads_recorded_blob_after_working_bytes_change(tmp_path):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(tmp_path), *args]).decode().strip()
    git("init")
    target = tmp_path / "record.txt"
    target.write_bytes(b"historical\n")
    git("add", "--", "record.txt")
    git("-c", "user.name=Evidence Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-m", "fixture")
    commit = git("rev-parse", "HEAD")
    target.write_bytes(b"current substitute\n")
    resolver = GitResolver({"carrier": tmp_path})
    assert resolver.read("carrier", commit, "record.txt") == b"historical\n"
    assert resolver.read("carrier", "0" * 40, "record.txt") is None
    assert resolver.read("carrier", commit, "../record.txt") is None
    assert resolver.read("carrier", "HEAD", "record.txt") is None
