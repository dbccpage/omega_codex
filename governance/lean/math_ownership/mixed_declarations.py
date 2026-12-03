"""Report declaration-level ownership decisions for the reviewed mixed Lean sources."""

import argparse
import csv
import hashlib
import io
import json
from collections import Counter
from pathlib import Path, PurePosixPath

from audit import HERE, git, pinned, tree
from compare_moves import MAP, read_checkpoint


COLUMNS = ("path", "sha256", "line", "end_line", "name", "action", "owner")


def load_decisions(contents):
    decisions = {}
    with io.StringIO(contents.decode("utf-8"), newline="") as source:
        rows = csv.DictReader(source, delimiter="\t")
        if tuple(rows.fieldnames or ()) != COLUMNS:
            raise ValueError("Unexpected mixed declaration ledger columns")
        for row in rows:
            if set(row) != set(COLUMNS) or not all(row.values()):
                raise ValueError(f"Incomplete mixed declaration row at line {rows.line_num}")
            start, end = int(row["line"]), int(row["end_line"])
            key = (row["path"], row["name"], start, end)
            if key in decisions or start < 1 or end < start:
                raise ValueError(f"Duplicate declaration or invalid span: {key}")
            owner = PurePosixPath(row["owner"])
            if row["action"] == "propose_extraction":
                if (not owner.is_relative_to("fm/lean/Math") or owner.suffix != ".lean"
                        or ".." in owner.parts or "\\" in row["owner"] or str(owner) != row["owner"]):
                    raise ValueError(f"Invalid proposed math owner for {key}")
            elif row["action"] != "retain_with_caller" or row["owner"] != row["path"]:
                raise ValueError(f"Invalid mixed declaration action or caller for {key}")
            decisions[key] = row
    return decisions


def declaration_report(sources, decisions, blobs, moves):
    files = []
    seen = set()
    for path, row in sorted(sources.items()):
        location = path if path in blobs else moves.get(path)
        actual = blobs.get(location)
        if actual == row["git_blob"]:
            state = "same_source" if location == path else "registered_move"
        else:
            state = "missing_source" if actual is None else "changed_source"
        declarations = []
        for declaration in row["declarations"]:
            key = (path, declaration["name"], declaration["line"], declaration["end_line"])
            selection = decisions.get(key)
            item = dict(declaration, action="unreviewed")
            if selection is not None:
                if key in seen or selection["sha256"] != row["sha256"]:
                    raise ValueError(f"Ambiguous declaration or mismatched source digest: {key}")
                seen.add(key)
                item.update(action=selection["action"], owner=selection["owner"])
                if state in ("missing_source", "changed_source"):
                    item.update(action="needs_revalidation", prior_action=selection["action"])
                elif selection["action"] == "retain_with_caller":
                    item["owner"] = location
            declarations.append(item)
        files.append({"source": path, "source_sha256": row["sha256"], "source_blob": row["git_blob"],
                      "current_path": location if actual is not None else None, "current_blob": actual,
                      "source_state": state, "syntax_status": row["syntax_status"],
                      "stock_parser_errors": row["stock_parser_errors"], "elaboration": row["elaboration"]["status"],
                      "file_decision": row["review"]["reason"], "file_evidence": row["review"]["evidence"],
                      "declarations": declarations})
    unused = decisions.keys() - seen
    if unused:
        raise ValueError(f"Ledger entry has no matching mixed source declaration: {min(unused)}")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--target", required=True, help="Git revision whose active sources should be compared")
    parser.add_argument("--summary", action="store_true", help="Print counts instead of per-file JSON Lines")
    args = parser.parse_args()
    checkpoint, rows = read_checkpoint(args.checkpoint)
    trusted = json.loads((HERE / "checkpoints/complete-ownership-summary.json").read_bytes())
    if any(checkpoint[key] != trusted[key] for key in ("revision", "catalog_sha256")):
        raise ValueError("Mixed declarations require the published Slice 2 catalog digest and revision")
    target = git("rev-parse", "--verify", "--end-of-options", args.target + "^{commit}").decode().strip()
    sources = {path: row for path, row in rows.items() if row["review"]["disposition"] == "extract_math"}
    moves = json.loads(pinned(target, MAP)) if list(tree(target, MAP)) else {}
    paths = set(sources) | {moves[p] for p in sources if p in moves}
    blobs = {p: oid for p, mode, _, oid in tree(target, *sorted(paths)) if mode in ("100644", "100755")}
    ledger = (HERE / "mixed_declarations.tsv").read_bytes()
    files = declaration_report(sources, load_decisions(ledger), blobs, moves)
    edition = {"catalog_sha256": checkpoint["catalog_sha256"], "source_revision": checkpoint["revision"],
               "ledger_sha256": hashlib.sha256(ledger).hexdigest(), "target_revision": target}
    if args.summary:
        counts = Counter(d["action"] for f in files for d in f["declarations"])
        summary = dict(edition, files=len(files), named_declarations=counts.total(), actions=counts,
                       source_states=Counter(f["source_state"] for f in files),
                       syntax=Counter(f["syntax_status"] for f in files),
                       elaboration=Counter(f["elaboration"] for f in files))
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        for row in files:
            print(json.dumps(edition | row, sort_keys=True, ensure_ascii=False))


if __name__ == "__main__":
    main()
