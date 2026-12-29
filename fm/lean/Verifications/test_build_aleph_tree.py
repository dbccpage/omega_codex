"""Regression tests for `fm/lean/Aleph/build_aleph_tree.py` and `review.py`."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[3]
BUILD_PATH = REPO / "fm/lean/Aleph/build_aleph_tree.py"
REVIEW_PATH = (
    REPO
    / "experiments/.0_project_anomalon_codename_woland/aleph_slow_walk/code/review.py"
)


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


bat = _load("test_build_aleph_tree_mod", BUILD_PATH)
rev = _load("test_review_mod", REVIEW_PATH)


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    return path


def _make_repo(tmp_path: Path) -> tuple[Path, Path, Path]:
    fm = tmp_path / "fm/lean"
    ale = fm / "Aleph"
    ale.mkdir(parents=True)
    return tmp_path, fm, ale


def test_parent_and_descendant_addresses_both_orders():
    a = {"0.1": [{"stem": "Parent", "file": "fm/lean/Aleph/0.1.Parent.lean"}],
         "0.1.2": [{"stem": "Child", "file": "fm/lean/Aleph/0.1.2.Child.lean"}]}
    b = dict(reversed(list(a.items())))
    for addr_map in (a, b):
        tree = bat.build_address_tree(addr_map)
        parent = tree["0"]["children"]["1"]
        assert parent["address"] == "0.1"
        assert parent["files"] == a["0.1"]
        assert parent["children"]["2"]["address"] == "0.1.2"
        assert parent["children"]["2"]["files"] == a["0.1.2"]


def test_shared_address_and_malformed_and_unsupported_rung(tmp_path: Path):
    repo, fm, ale = _make_repo(tmp_path)
    _write(ale / "0.0.0.0.0.Beta.lean", "import Init\n")
    _write(ale / "0.0.0.0.0.Alpha.lean", "import Init\n")
    _write(ale / "0.Single.lean", "import Init\n")
    _write(ale / "0..Bad.lean", "import Init\n")
    _write(ale / "0.10.0.0.0.BadRung.lean", "import Init\n")
    _write(ale / "0.1.Parent.lean", "import Init\n")
    _write(ale / "0.1.2.Child.lean", "import Init\n")

    m = bat.build_manifest(repo_root=repo, fm_root=fm, aleph_root=ale)
    leaf = m["tree"]["0"]["children"]["0"]["children"]["0"]["children"]["0"]["children"]["0"]
    assert [f["stem"] for f in leaf["files"]] == ["Alpha", "Beta"]
    assert m["counts"]["shared_addresses"] == 1
    assert m["counts"]["address_nodes"] == 3
    assert m["counts"]["address_files"] == 4
    assert sorted(m["malformed_address_lean_modules"]) == [
        "fm/lean/Aleph/0..Bad.lean",
        "fm/lean/Aleph/0.10.0.0.0.BadRung.lean",
        "fm/lean/Aleph/0.Single.lean",
    ]
    for bad in ("0", "0.10.0.0.0", "a.0"):
        with pytest.raises(ValueError):
            bat.build_address_tree({bad: [{"stem": "X", "file": "f"}]})


def test_quoted_names_nested_comments_and_kernel_boundaries(tmp_path: Path):
    repo, fm, ale = _make_repo(tmp_path)
    _write(ale / "0.0.0.0.4.FiberObstruction.lean", "import Init\n")
    _write(ale / "foo-bar.lean", "import Std\n")
    _write(
        ale / "0.0.0.0.5.Clean.lean",
        "/- outer /- inner import Mathlib -/ import Mathlib -/\n"
        "-- import Mathlib\n"
        "import Aleph.«0.0.0.0.4.FiberObstruction»\n"
        "/-! doc ends header -/\n"
        "import Mathlib\n",
    )
    _write(ale / "0.0.0.0.6.StdUser.lean", "import Aleph.«foo-bar»\n")
    _write(ale / "0.0.0.0.7.HostUser.lean", "import Lean\n")
    _write(ale / "0.0.0.0.8.MathUser.lean", "import Mathlib.Data.Nat.Basic\n")
    _write(ale / "0.0.0.0.9.MissingUser.lean", "import NoSuchMod\n")
    _write(ale / "0.0.0.1.0.BadHeader.lean", "import all\n")

    modmap = bat.build_module_map(repo_root=repo, fm_root=fm, aleph_root=ale)
    got = {
        name: bat.classify_closure(ale / name, modmap, repo_root=repo)["class"]
        for name in (
            "0.0.0.0.5.Clean.lean",
            "0.0.0.0.6.StdUser.lean",
            "0.0.0.0.7.HostUser.lean",
            "0.0.0.0.8.MathUser.lean",
            "0.0.0.0.9.MissingUser.lean",
            "0.0.0.1.0.BadHeader.lean",
        )
    }
    assert got == {
        "0.0.0.0.5.Clean.lean": "INIT_ONLY",
        "0.0.0.0.6.StdUser.lean": "STD_BOUND",
        "0.0.0.0.7.HostUser.lean": "LEAN_HOST_BOUND",
        "0.0.0.0.8.MathUser.lean": "MATHLIB_BOUND",
        "0.0.0.0.9.MissingUser.lean": "UNRESOLVED",
        "0.0.0.1.0.BadHeader.lean": "UNRESOLVED",
    }


def test_deterministic_self_manifest_coverage_and_review_loader(tmp_path: Path):
    repo, fm, ale = _make_repo(tmp_path)
    _write(ale / "0.1.Parent.lean", "import Init\n")
    _write(ale / "0.1.2.Child.lean", "import Init\n")
    _write(ale / "Sciences/S.lean", "import Mathlib\n")
    _write(ale / "AlephExternal/Sciences/E.lean", "import Init\n")
    _write(ale / "note.md", "hi\n")
    _write(ale / "__pycache__/junk.pyc", "x")

    bat.write_manifest(repo_root=repo, fm_root=fm, aleph_root=ale)
    first = (ale / "_aleph_tree.json").read_bytes()
    bat.write_manifest(repo_root=repo, fm_root=fm, aleph_root=ale)
    second = (ale / "_aleph_tree.json").read_bytes()
    assert first == second

    data = json.loads(first.decode("utf-8"))
    assert data["schema"] == "aleph_address_tree_v2"
    inv = {e["path"]: e for e in data["file_inventory"]}
    disk = {
        p.relative_to(repo).as_posix()
        for p in ale.rglob("*")
        if p.is_file() and "__pycache__" not in p.parts
    }
    assert set(inv) == disk
    me = inv["fm/lean/Aleph/_aleph_tree.json"]
    assert me["self_manifest"] is True and me["byte_size"] is None and me["sha256"] is None
    for path, entry in inv.items():
        if path != "fm/lean/Aleph/_aleph_tree.json":
            raw = (repo / path).read_bytes()
            assert entry["byte_size"] == len(raw)
            assert entry["sha256"] == hashlib.sha256(raw).hexdigest()

    rows, counts, _ = rev.manifest(ale)
    assert counts["address_files"] == 2
    assert "0.1.Parent.lean" in rows and "0.1.2.Child.lean" in rows

    sample = (
        REPO
        / "experiments/.0_project_anomalon_codename_woland/aleph_slow_walk/sample/fm/lean/Aleph"
    )
    _, scounts, _ = rev.manifest(sample)
    assert scounts["total_files"] > 0

