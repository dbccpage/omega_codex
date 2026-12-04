"""Compare a saved lean4 ownership catalogue to another Git revision."""

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path

from audit import git, pinned, pinned_blobs, tree


MAP = "dag/derivations/lean_receipt_relocations.json"


def read_checkpoint(directory: Path):
    summary = json.loads((directory / "summary.json").read_bytes())
    contents = (directory / "catalog.jsonl").read_bytes()
    if hashlib.sha256(contents).hexdigest() != summary["catalog_sha256"]:
        raise ValueError("Catalogue digest differs from its summary")
    revision = summary["revision"]
    inputs = {path: oid for path, _, _, oid in tree(revision, "lean4") if path.endswith(".lean")}
    rows = {}
    for line in contents.splitlines():
        row = json.loads(line)
        path = row["path"]
        if path in rows or row["revision"] != revision or inputs.get(path) != row["git_blob"]:
            raise ValueError(f"Catalogue row does not match its pinned Git input: {path}")
        rows[path] = row
    if rows.keys() != inputs.keys() or len(rows) != summary["paths"]:
        raise ValueError("Catalogue does not cover the pinned lean4 tree")
    for path, data in pinned_blobs(revision, set(rows)):
        if hashlib.sha256(data).hexdigest() != rows[path].get("sha256"):
            raise ValueError(f"Catalogue SHA-256 differs from pinned source: {path}")
    return summary, rows


def compare(directory: Path, target_ref: str):
    checkpoint, rows = read_checkpoint(directory)
    target = git("rev-parse", "--verify", "--end-of-options", target_ref + "^{commit}").decode().strip()
    relocations = json.loads(pinned(target, MAP)) if list(tree(target, MAP)) else {}
    wanted_blobs = {row["git_blob"] for row in rows.values()}
    destinations = {relocations[path] for path in rows if path in relocations}
    target_sources = {}
    copies = defaultdict(list)
    for path, mode, _, oid in tree(target):
        if not path.endswith(".lean") or mode not in ("100644", "100755"):
            continue
        if path.startswith("lean4/") or path in destinations:
            target_sources[path] = oid
        if oid in wanted_blobs:
            copies[oid].append(path)

    changes = []
    counts = Counter()
    moved_by_review = Counter()
    for path, row in rows.items():
        blob = row["git_blob"]
        at_source = target_sources.get(path)
        if at_source == blob:
            counts["same_path_and_blob"] += 1
            continue
        destination = relocations.get(path)
        if at_source is not None:
            status = "source_contents_changed"
        elif destination and target_sources.get(destination) == blob:
            status = "registered_move_same_blob"
            moved_by_review[row["review"]["status"]] += 1
        elif destination:
            status = "registered_destination_missing_or_changed"
        elif copies[blob]:
            status = "unregistered_exact_copy"
        else:
            status = "source_missing"
        counts[status] += 1
        changes.append({
            "source_path": path, "source_blob": blob, "source_sha256": row["sha256"],
            "path_status": status, "target_blob_at_source_path": at_source,
            "registered_destination": destination,
            "target_blob_at_registered_destination": target_sources.get(destination),
            "byte_identical_paths_at_target": sorted(copies[blob]),
            "baseline_review": row["review"]["status"],
            "baseline_disposition": row["review"]["disposition"],
            "baseline_proposed_path": row["review"].get("canonical_path"),
        })
    lean4_paths = {path for path in target_sources if path.startswith("lean4/")}
    return {
        "baseline_revision": checkpoint["revision"], "baseline_paths": len(rows),
        "baseline_catalog_sha256": checkpoint["catalog_sha256"], "target_revision": target,
        "target_lean4_paths": len(lean4_paths), "new_lean4_paths": sorted(lean4_paths - rows.keys()),
        "path_counts": dict(counts), "registered_moves_by_baseline_review": dict(moved_by_review),
        "relocation_map": MAP, "changes": changes,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, required=True, help="Directory containing the saved audit")
    parser.add_argument("--target", required=True, help="Git commit or ref to compare against the checkpoint")
    parser.add_argument("--summary", action="store_true", help="Omit individual path changes from the verified comparison")
    args = parser.parse_args()
    comparison = compare(args.checkpoint, args.target)
    if args.summary:
        del comparison["changes"]
    print(json.dumps(comparison, indent=2, sort_keys=True))
