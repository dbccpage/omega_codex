"""Runtime inventory bounds apply before allocating untrusted file contents."""

import io
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters import windows_research_runtime as runtime


def test_aggregate_budget_refuses_next_file_before_read(tmp_path, monkeypatch):
    (tmp_path / "a.exe").write_bytes(b"a" * 8)
    (tmp_path / "b.dll").write_bytes(b"b" * 8)
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", 12, raising=False)
    opened = []
    original = Path.open

    def observed(path, *args, **kwargs):
        opened.append(path.name)
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "open", observed)
    with pytest.raises(ValueError, match="RUNTIME_SIZE_BOUND"):
        runtime.runtime_bytes(tmp_path)
    assert opened == ["a.exe"]


def test_growth_after_stat_still_uses_a_bounded_read(tmp_path, monkeypatch):
    (tmp_path / "a.exe").write_bytes(b"small")
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", 8, raising=False)
    reads = []

    class GrowingFile(io.BytesIO):
        def read(self, size=-1):
            reads.append(size)
            return super().read(size)

    monkeypatch.setattr(Path, "open", lambda *args, **kwargs: GrowingFile(b"x" * 20))
    with pytest.raises(ValueError, match="RUNTIME_SIZE_BOUND"):
        runtime.runtime_bytes(tmp_path)
    assert reads == [9]


def test_runtime_exactly_at_aggregate_bound_is_accepted(tmp_path, monkeypatch):
    files = {
        "python.exe": b"exe",
        "python312.dll": b"dll",
        "python312.zip": b"zip",
        "python312._pth": b"python312.zip\n.\n",
    }
    for name, raw in files.items():
        (tmp_path / name).write_bytes(raw)
    monkeypatch.setattr(runtime, "MAX_RUNTIME_BYTES", sum(map(len, files.values())), raising=False)
    assert runtime.runtime_bytes(tmp_path) == files
