"""Reconcile a directory catalog with source bytes, spans and counts at its Git commit."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import zip_longest
import json
from pathlib import Path
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def reconcile(catalog, summary):
    src = summary["source"]
    rev, root = src["revision"], src["root"]
    pathspec = [] if root == "." else ["--", ":(top,literal)" + root]
    listing = subprocess.check_output(["git", "ls-tree", "-rlz", "--full-tree", rev, *pathspec])
    files = {}
    for entry in listing.split(b"\0"):
        if entry:
            header, path = entry.split(b"\t", 1)
            if path.endswith(b".lean"):
                mode, kind, oid, size = header.split()
                require(kind == b"blob" and mode in (b"100644", b"100755"), f"nonregular source {path!r}")
                files[path.decode()] = (mode.decode(), oid, int(size))
    require(len(files) == src["tracked_lean_paths"], "tracked path count differs")
    require(len({oid for _, oid, _ in files.values()}) == src["unique_lean_blobs"], "distinct blob count differs")
    require(subprocess.check_output(["git", "rev-parse", f"{rev}:{'' if root == '.' else root}"]).decode().strip()
            == src["git_tree"], "directory tree differs")

    digest = sha256()
    subjects = defaultdict(Counter)
    checked, accepted = [], []
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as blobs:
        try:
            for path, line in zip_longest(sorted(files), catalog):
                require(line is not None and path is not None, "catalog length differs from Git inventory")
                digest.update(line)
                record = json.loads(line)
                source, place, rows = record["source"], record["placement"], record["declarations"]
                mode, oid, size = files[path]
                require((source["revision"], source["path"], source["git_mode"], source["git_blob"], source["bytes"])
                        == (rev, path, mode, oid.decode(), size), f"source identity differs at {path}")
                blobs.stdin.write(oid + b"\n")
                blobs.stdin.flush()
                require(blobs.stdout.readline().split() == [oid, b"blob", str(size).encode()], f"missing blob {oid!r}")
                data = blobs.stdout.read(size)
                require(len(data) == size and blobs.stdout.read(1) == b"\n", f"incomplete blob {oid!r}")
                require(source["sha256"] == sha256(data).hexdigest(), f"source SHA-256 differs at {path}")
                require(record["compiler"] == summary["compiler"], f"compiler differs at {path}")
                counts = subjects[place["subject"]]
                counts["files"] += 1
                counts["source_bytes"] += size
                counts["declarations"] += len(rows)
                counts[record["parse"]["status"] + "_files"] += 1
                counts[place["status"] + "_owner_files"] += 1
                if path.rsplit("/", 1)[-1] == "lakefile.lean":
                    require(source["role"] == "package", f"package role missing at {path}")
                    counts["package_files"] += 1
                if not rows:
                    counts["zero_declaration_files"] += 1
                offset, number = 0, 1
                for row in rows:
                    start, end = row["start_byte"], row["end_byte"]
                    require(offset <= start <= end <= size, f"invalid source span at {path}:{row['line']}")
                    number += data.count(b"\n", offset, start)
                    require(number == row["line"], f"start line differs at {path}:{number}")
                    number += data.count(b"\n", start, end)
                    require(number == row["end_line"], f"end line differs at {path}:{number}")
                    data[start:end].decode()
                    offset = end
                    status = row["disposition"]
                    counts[status] += 1
                    if row["kind"] == "Lean.Parser.Command.definition":
                        counts["definitions"] += 1
                    if status in ("checked_mappings", "equations_without_mapping"):
                        item = dict(path=path, git_blob=oid.decode(), name=row["name"],
                                    line=row["line"], translation=row["translation"])
                        (checked if status == "checked_mappings" else accepted).append(item)
        finally:
            blobs.stdin.close()
        require(blobs.wait() == 0, "Git batch read failed")
    require(digest.hexdigest() == summary["catalog_sha256"], "catalog SHA-256 differs")
    require(checked == summary["checked_mappings"] and accepted == summary["accepted_without_mapping"],
            "reviewed declaration summary differs")
    totals = Counter()
    for values in subjects.values():
        totals.update(values)
    require(dict(subjects) == summary["by_subject"] and totals == summary["totals"], "summary counts differ")
    return len(files), totals["declarations"], digest.hexdigest()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("summary", type=Path)
    args = parser.parse_args()
    with args.catalog.open("rb") as stream:
        files, declarations, digest = reconcile(stream, json.loads(args.summary.read_bytes()))
    print(f"Verified {files} Git paths, {declarations} declaration spans and catalog SHA-256 {digest}")
