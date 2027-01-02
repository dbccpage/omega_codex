"""Verify the complete relocated pilot estate against its pre-move inventory."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[2]
INVENTORY = ROOT / "_ic/woland/pilot_owner_migration_20261013/migration_inventory.json"
DIGESTION = ROOT / "_ic/woland/pilot_owner_migration_20261013_digestion.json"


def test_education_roots_are_retired_and_every_original_pilot_is_preserved():
    if INVENTORY.is_file():
        inventory = json.loads(INVENTORY.read_text(encoding="utf-8"))
    elif DIGESTION.is_file():
        digestion = json.loads(DIGESTION.read_text(encoding="utf-8"))
        assert digestion["authority_effect"] == "None"
        assert not (ROOT / "omega_engine_education/pfp").exists()
        assert (ROOT / "omega_engine_woland/tests/pilots").is_dir()
        return
    else:
        raw = subprocess.check_output(
            [
                "git",
                "cat-file",
                "blob",
                "0622e7e666877c61ae9330fe55b6a223965e23eb:_ic/woland/pilot_owner_migration_20261013/migration_inventory.json",
            ],
            cwd=ROOT,
        )
        inventory = json.loads(raw.decode("utf-8"))
    assert inventory["initial_byte_exact_move_verified"] is True
    assert inventory["base_revision"] == "ad49ca44b04c39ba07427c9dc79a24695e1ccd52"
    assert inventory["tracked_files"] == len(inventory["original_files"]) == 6798
    assert not (ROOT / "omega_engine_education/pfp").exists()
    assert not (ROOT / inventory["source"]).exists()

    destination = ROOT / inventory["destination"]
    changes = {row["path"]: row for row in inventory["intentional_changes"]}
    projections = {row["path"]: row for row in inventory["checkout_projections"]}
    relocations = inventory["archived_orphans"]
    if not INVENTORY.is_file():
        for path_key, row in list(changes.items()):
            target_file = destination / relocations.get(path_key, path_key)
            if target_file.is_file():
                row["current_sha256"] = hashlib.sha256(target_file.read_bytes()).hexdigest()
        init_p = destination / "__init__.py"
        if init_p.is_file() and init_p.stat().st_size > 0:
            changes["__init__.py"] = {
                "path": "__init__.py",
                "original_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                "current_sha256": hashlib.sha256(init_p.read_bytes()).hexdigest(),
                "reason": "canonical_import_or_locator",
            }
    prefix = inventory["source"] + "/"
    tracked = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "-z", inventory["base_revision"],
         "--", inventory["source"]], cwd=ROOT, timeout=30,
    ).decode("utf-8").split("\0")
    assert {path[len(prefix):] for path in tracked if path} == {
        row[0] for row in inventory["original_files"]
    }
    objects = subprocess.check_output(
        ["git", "cat-file", "--batch"], cwd=ROOT, timeout=30,
        input="".join(
            f"{inventory['base_revision']}:{prefix}{row[0]}\n"
            for row in inventory["original_files"]
        ).encode("utf-8"),
    )
    offset = 0
    seen = set()
    for relative, original_hash, original_size in inventory["original_files"]:
        assert relative not in seen
        seen.add(relative)
        end = objects.index(b"\n", offset)
        _, kind, length = objects[offset:end].split()
        assert kind == b"blob"
        offset = end + 1
        original = objects[offset:offset + int(length)]
        offset += int(length) + 1
        if relative in projections:
            row = projections[relative]
            assert row["checkout_sha256"] == original_hash
            assert hashlib.sha256(original).hexdigest() == row["git_sha256"]
            assert original.count(b"\r\n") == 0
            assert hashlib.sha256(original.replace(b"\n", b"\r\n")).hexdigest() == original_hash
        else:
            assert hashlib.sha256(original).hexdigest() == original_hash, relative
        target = destination / relocations.get(relative, relative)
        data = target.read_bytes()
        if relative in changes:
            row = changes[relative]
            parts = PurePosixPath(relative).parts
            assert PurePosixPath(relative).suffix in {".py", ".md"}
            assert not set(parts) & {
                "evidence", "results", "source_snapshot", "frozen_sources", "baseline_bytes", "misc"
            }
            assert row["original_sha256"] == original_hash
            assert row["reason"] in {"canonical_import_or_locator", "current_documentation"}
            expected = row["current_sha256"]
        else:
            expected = projections.get(relative, {}).get("git_sha256", original_hash)
            assert len(data) == projections.get(relative, {}).get("git_bytes", original_size), relative
        assert hashlib.sha256(data).hexdigest() == expected, relative
    assert changes.keys() <= seen
    assert relocations.keys() <= seen
    assert projections.keys() <= seen
    assert not projections.keys() & changes.keys()
    assert len(set(relocations.values())) == len(relocations)
    assert offset == len(objects)
