"""Select AlephIR campaign batch 001: up to 75 ready Aleph files, dependency-closed.

AuthorityEffect: None.

Reuses the prediction in ready_files.py (repo root) against fm/lean/_lean_tree.
Picks the first N ready Aleph files by path, then adds every ready Aleph file
their imports need (the dependency closure), so the chosen set can be built as
one isolated Lake project. Writes the file list as JSON for build_batch.py.
"""
from __future__ import annotations

import collections
import glob
import gzip
import json
import os
import sys

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
sys.path.insert(0, os.path.join(REPO, "fm", "code"))
from lean_estate.domain.batch import declarations  # noqa: E402

OWN = "Aleph AlephIR Derivations NormalForms OmegaEngine ProofChecks Verifications".split()
CORE = {"Init", "Std", "Lean", "Lake"}
MATHLIB = {"Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible"}
BATCH_SIZE = 75


def load_mods():
    mods = collections.defaultdict(list)
    for path in glob.glob(os.path.join(REPO, "fm/lean/_lean_tree/**/*.jsonl.gz"), recursive=True):
        if "_dup" in path:
            continue
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            for line in fh:
                r = json.loads(line)
                mods[r["module"]].append(r)
    return mods


def pick(mods, name):
    return min(mods[name], key=lambda r: r["collection"] not in OWN) if name in mods else None


def lane(mods, rec):
    seen, todo, mathlib, outside = set(), list(rec["imports"]), False, False
    missing = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        top = name.split(".")[0]
        if top in CORE:
            continue
        if top in MATHLIB:
            mathlib = True
            continue
        r = pick(mods, name)
        if r is None:
            missing.add(name)
            continue
        outside |= r["collection"] not in OWN
        todo += r["imports"]
    return ("MISSING_IMPORT" if missing else "MATHLIB" if mathlib
            else "NEEDS_MATH_COLLECTION" if outside else "READY"), missing


def main():
    mods = load_mods()
    own = [pick(mods, m) for m in mods if pick(mods, m)["collection"] in OWN]
    ready_by_module = {}
    stale = 0
    for r in own:
        k, _miss = lane(mods, r)
        if k != "READY":
            continue
        if not os.path.exists(os.path.join(REPO, "fm/lean", r["path"])):
            stale += 1
            continue
        ready_by_module[r["module"]] = r

    aleph_ready = sorted(m for m, r in ready_by_module.items() if r["collection"] == "Aleph")
    seed_modules = aleph_ready[:BATCH_SIZE]
    closure_modules = set(seed_modules)
    todo = list(seed_modules)
    while todo:
        m = todo.pop()
        for imp in ready_by_module[m]["imports"]:
            top = imp.split(".")[0]
            if top in CORE:
                continue
            if imp in ready_by_module and imp not in closure_modules:
                closure_modules.add(imp)
                todo.append(imp)

    files = []
    theorem_total = 0
    for m in sorted(closure_modules):
        r = ready_by_module[m]
        p = os.path.join(REPO, "fm/lean", r["path"])
        n_thm = 0
        if os.path.exists(p):
            text = open(p, encoding="utf-8", errors="replace").read()
            for kind, _name, _fp in declarations(text):
                n_thm += kind in ("theorem", "lemma")
        theorem_total += n_thm
        files.append({"module": m, "path": r["path"], "collection": r["collection"], "imports": r["imports"],
                       "theorems": n_thm, "seed": m in seed_modules})

    out = {
        "batch_id": "campaign-001",
        "seed_count": len(seed_modules),
        "closure_count": len(files),
        "theorems": theorem_total,
        "stale_inventory_entries_skipped": stale,
        "files": files,
    }
    out_path = os.path.join(os.path.dirname(__file__), "batch_001_manifest.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(f"seed files {len(seed_modules)}, closure files {len(files)}, theorems {theorem_total}")
    print(f"manifest: {out_path}")


if __name__ == "__main__":
    main()
