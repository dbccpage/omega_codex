"""Reconcile the published ownership cohort to a committed Rust tree. Run as a module."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import sys

from governance.rust.math_ownership import census, inspection
from .cargo_routes import routes
from .findings import disposition, load_decisions
from .git_sources import (EDITION, SOURCE, ancestor, historical_rows, moved_paths, read_blobs,
                          revision, tree)

HERE = Path(__file__).resolve().parent
STATUSES = ("carried_open", "revalidated_open", "resolved_by_receipt", "justified_exception",
            "pending_evidence")


def match_files(rows, current, moves):
    """A registered destination outranks reuse of its former spelling."""
    claims = defaultdict(list)
    for row in rows:
        dest, _ = moves.get(row["path"], (row["path"], None))
        claims[dest].append(row["file_id"])
    matches, occupied = {}, set()
    for row in rows:
        old = row["path"]
        dest, move = moves.get(old, (old, None))
        if dest in current and len(claims[dest]) == 1:
            occupied.add(dest)
            matches[old] = (dest, move)
        else:
            matches[old] = (None, move)
    contested = {p: sorted(ids) for p, ids in claims.items() if p in current and len(ids) > 1}
    return matches, current.keys() - occupied, contested


def report(target):
    if not ancestor(EDITION, target):
        raise ValueError(f"The target must contain published ledger edition {EDITION}")
    rows, progress = historical_rows()
    old = tree(SOURCE)
    target_tree = tree(target)
    current = {p: oid for p, oid in target_tree.items() if p.endswith(".rs")}
    blobs = read_blobs(set(target_tree.values()) | {old[r["path"]] for r in rows})
    inputs = {p: blobs[oid] for p, oid in target_tree.items()}
    hashes = {oid: census.digest(data) for oid, data in blobs.items()}
    memberships, cargo = routes(inputs, target)
    moves = moved_paths(target)
    matches, extras, contested = match_files(rows, current, moves)
    cohort = {f["finding_id"] for row in rows for f in row["findings"] if f["status"] == "open"}
    reviews, successors = load_decisions(target, cohort)
    unmatched_blobs = defaultdict(list)
    for p in sorted(extras):
        unmatched_blobs[current[p]].append(p)

    files, findings = [], []
    raw, identities = Counter(), Counter()
    open_ids = set()
    historical_paths = {row["path"] for row in rows}
    raw["current_only"] = len(current.keys() - historical_paths)
    candidates = set(contested)
    for row in rows:
        path = row["path"]
        fid = row["file_id"]
        historical_sha = hashes[old[path]]
        if row["sha256"] != historical_sha or row["review"]["reviewed_sha256"] != historical_sha:
            raise ValueError(f"Historical source differs from reviewed bytes for {fid}")
        if path not in current:
            raw["historical_only"] += 1
        else:
            raw["same_path_same_blob" if current[path] == old[path] else "same_path_edited"] += 1
        dest, move = matches[path]
        sha = hashes[current[dest]] if dest else None
        if dest is None:
            relation = "unmatched_historical"
        else:
            prefix = "registered_move" if move else "same_path"
            relation = prefix + ("_same_blob" if sha == historical_sha else "_edited")
        identities[relation] += 1
        entry = {"file_id": fid, "historical_path": path, "historical_sha256": historical_sha,
                 "current_path": dest, "current_sha256": sha, "relation": relation}
        if move:
            entry["move_commit"] = move
            entry["registered_destination"] = moves[path][0]
            if path in current:
                entry["reused_historical_path"] = path
        if dest is None:
            expected = moves.get(path, (path, None))[0]
            if expected in contested:
                entry["competing_file_ids"] = contested[expected]
            possible = unmatched_blobs.get(old[path], [])
            entry["unconfirmed_same_blob_candidates"] = possible
            candidates.update(possible)
        else:
            entry["cargo"] = memberships[dest]
        files.append(entry)
        for finding in row["findings"]:
            if finding["status"] != "open":
                continue
            key = finding["finding_id"]
            if key in open_ids:
                raise ValueError(f"Duplicate historical open finding ID {key}")
            open_ids.add(key)
            inspection.check_span(finding["evidence"], blobs[old[path]])
            decision = disposition(row, finding, dest, inputs, sha, reviews, successors)
            findings.append({"finding_id": key, "file_id": fid, "historical_path": path,
                             "historical_sha256": historical_sha,
                             "historical_evidence": finding["evidence"],
                             "capability": finding["capability"], "current_path": dest,
                             "current_sha256": sha, "relation": relation, **decision})

    for path in sorted(extras):
        relation = "unconfirmed_candidate" if path in candidates else "outside_historical_cohort"
        identities[relation] += 1
        files.append({"file_id": None, "historical_path": None, "historical_sha256": None,
                      "current_path": path, "current_sha256": hashes[current[path]],
                      "relation": relation,
                      "reuses_historical_path": path in historical_paths, "cargo": memberships[path]})
    if (len(open_ids) != progress["open_findings"] or not set(successors) <= open_ids
            or not {key for key, _ in reviews} <= open_ids):
        raise ValueError("Open finding population differs from the bound cohort")
    accounted = [r["current_path"] for r in files if r["current_path"] is not None]
    if len(accounted) != len(current) or set(accounted) != current.keys():
        raise ValueError("The file report does not partition current Rust paths")
    files.sort(key=lambda r: (r["historical_path"] is None, r["historical_path"] or r["current_path"]))
    findings.sort(key=lambda r: r["finding_id"])
    statuses = Counter(r["status"] for r in findings)
    summary = {
        "schema": "omega.rust-math-ownership.cohort/v1", "ledger_revision": EDITION,
        "historical_source_revision": SOURCE, "ledger_sha256": progress["ownership_sha256"],
        "target_revision": target, "historical_files": len(rows), "current_paths": len(current),
        "same_path_comparison": dict(raw), "file_identities": dict(identities),
        "historical_open_findings": len(open_ids),
        "dispositions": {status: statuses[status] for status in STATUSES},
        "open_in_historical_cohort": statuses["carried_open"] + statuses["revalidated_open"],
        "finding_source_relations": dict(Counter(f["relation"] for f in findings)), "cargo": cargo,
        "reports": {name: {"rows": len(records), "sha256": report_digest(records)}
                    for name, records in (("files", files), ("findings", findings))},
    }
    return summary, files, findings


def report_digest(records):
    digest = hashlib.sha256()
    for row in records:
        digest.update(census.encode(row))
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", default="HEAD", help="Committed revision to compare")
    parser.add_argument("--report", choices=("summary", "files", "findings"), default="summary")
    parser.add_argument("--check", action="store_true", help="Require a matching published checkpoint")
    args = parser.parse_args()
    target = revision(args.target)
    summary, files, findings = report(target)
    if args.check:
        expected = json.loads((HERE / "checkpoints.json").read_text()).get(target)
        if expected != summary:
            parser.exit(1, f"Missing or differing checkpoint for {target}\n")
    if args.report == "summary":
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        for row in files if args.report == "files" else findings:
            sys.stdout.buffer.write(census.encode(row))


if __name__ == "__main__":
    main()
