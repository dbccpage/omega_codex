"""Select an AlephIR campaign batch of ready Aleph files with complete closures.

AuthorityEffect: None.

A seed is accepted only if every import, followed to the end, resolves to one
existing file of our own collections whose hash matches the inventory
(fm/lean/_lean_tree). Seeds of earlier batches (campaign_progress.json) are
skipped. An existing manifest is never overwritten.

    python3 select_batch.py 002          # select the next batch
    python3 select_batch.py --check 001  # re-validate a recorded manifest
"""
from __future__ import annotations

import collections
import glob
import gzip
import hashlib
import json
import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
LEAN_ROOT = REPO / "fm" / "lean"
PROGRESS = HERE / "campaign_progress.json"
OWN = set("Aleph AlephIR Derivations NormalForms OmegaEngine ProofChecks Verifications".split())
CORE = {"Init", "Std", "Lean", "Lake"}
BATCH_SIZE = 100  # batch 001 used 75


def load_mods() -> dict:
    mods = collections.defaultdict(list)
    for path in glob.glob(str(LEAN_ROOT / "_lean_tree" / "**" / "*.jsonl.gz"), recursive=True):
        if "_dup" in path:
            continue
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            for line in fh:
                record = json.loads(line)
                mods[record["module"]].append(record)
    return mods


def resolver(mods: dict, root: Path):
    """``resolve(module) -> (record, None)`` or ``(None, reason)``."""

    @lru_cache(maxsize=None)
    def resolve(name: str):
        records = mods.get(name, [])
        if not records:
            return None, "missing-module"
        own = [r for r in records if r["collection"] in OWN]
        if not own:
            return None, "outside-own-collections"
        current = []
        for record in own:
            path = root / record["path"]
            if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == record["sha256"]:
                current.append(record)
        if not current:
            return None, "stale-inventory"
        if len({r["sha256"] for r in current}) > 1:
            return None, "ambiguous-module"
        return min(current, key=lambda r: r["path"]), None

    return resolve


def closure(seed: str, resolve) -> tuple[dict | None, str | None]:
    """Every module ``seed`` needs, or why the seed cannot be accepted."""
    found, todo = {}, [(seed, None)]
    while todo:
        name, importer = todo.pop()
        if name in found or name.split(".")[0] in CORE:
            continue
        record, reason = resolve(name)
        if record is None:
            return None, f"{reason}: {name}" + (f" imported by {importer}" if importer else "")
        found[name] = record
        todo += [(imp, name) for imp in record["imports"]]
    return found, None


def check(manifest: dict, resolve) -> list[str]:
    """Problems in a recorded manifest: unresolved or omitted dependencies."""
    listed = {f["module"] for f in manifest["files"]}
    problems = []
    for entry in manifest["files"]:
        record, reason = resolve(entry["module"])
        if record is None:
            problems.append(f"{reason}: {entry['module']}")
        elif record["path"] != entry["path"]:
            problems.append(f"resolves elsewhere: {entry['module']} -> {record['path']}")
        problems += [f"omitted dependency: {imp} imported by {entry['module']}"
                     for imp in entry["imports"]
                     if imp.split(".")[0] not in CORE and imp not in listed]
    return problems


def select(batch_id: str, mods: dict, resolve, used: set, size: int = BATCH_SIZE) -> dict:
    aleph = sorted(name for name, records in mods.items()
                   if any(r["collection"] == "Aleph" for r in records))
    seeds, files, rejected = [], {}, {}
    for name in aleph:
        if len(seeds) == size:
            break
        if name in used:
            continue
        found, reason = closure(name, resolve)
        if found is None:
            rejected[name] = reason
            continue
        seeds.append(name)
        files.update(found)
    return {
        "batch_id": batch_id,
        "seed_count": len(seeds),
        "closure_count": len(files),
        "rejected_seeds": rejected,
        "files": [{"module": m, "path": r["path"], "sha256": r["sha256"], "collection": r["collection"],
                   "imports": r["imports"], "seed": m in seeds} for m, r in sorted(files.items())],
    }


def main(argv: list[str]) -> int:
    if len(argv) != (2 if argv[:1] == ["--check"] else 1):
        print("usage: select_batch.py <batch id> | --check <batch id>")
        return 2
    mods = load_mods()
    resolve = resolver(mods, LEAN_ROOT)
    if argv[:1] == ["--check"]:
        manifest = json.loads((HERE / f"batch_{argv[1]}_manifest.json").read_text(encoding="utf-8"))
        problems = check(manifest, resolve)
        print(json.dumps({"files": len(manifest["files"]), "problems": problems}, indent=2))
        return 1 if problems else 0
    batch_id = argv[0]
    out = HERE / f"batch_{batch_id}_manifest.json"
    if out.exists():
        print(f"{out.name} exists; recorded manifests are not overwritten")
        return 2
    progress = json.loads(PROGRESS.read_text(encoding="utf-8"))
    used = {m for seeds in progress["batches"].values() for m in seeds}
    manifest = select(batch_id, mods, resolve, used)
    out.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    progress["batches"][batch_id] = [f["module"] for f in manifest["files"] if f["seed"]]
    PROGRESS.write_text(json.dumps(progress, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"seeds {manifest['seed_count']}, files {manifest['closure_count']}, "
          f"rejected {len(manifest['rejected_seeds'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
