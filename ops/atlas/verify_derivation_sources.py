"""Check the Lean source relocation table and replay the recovered-source SHA-256 lists."""
import csv
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
DAG = "dag/derivations/"
SOURCE_EDITION = "1ec5acfacd0a67b880f4ed90804824a13fc00eae"
RECOVERED = ROOT / DAG / "integration/recovered_sources"

# These catalogs were edited after the raw-source capture. Their SHA lists name this edition.
CAPTURE = "3445e56f5aee43001442e5d3b28a430e3ad57525"
CAPTURED_CATALOGS = {"external_sources/source-map.json", "papers_lean_recovery/inventory.json"}


def verify():
    with (ROOT / "dag/derivation_layout.tsv").open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    moves = {row["previous_path"]: row["current_path"] for row in rows}
    if len(moves) != len(rows):
        raise ValueError("Repeated original path in derivation_layout.tsv")
    index = {}
    data = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=ROOT)
    for entry in data.split(b"\0"):
        if entry:
            info, path = entry.decode().split("\t", 1)
            mode, oid, stage = info.split()
            if stage != "0":
                raise ValueError(f"Unmerged file: {path}")
            if path.startswith(DAG) and path.lower().endswith(".lean"):
                raise ValueError(f"Lean source under dag/derivations: {path}")
            index[path] = mode, oid

    sources = [row for row in rows if row["kind"] == "lean-source"]
    inputs = [row for row in rows if row["kind"] == "proof-input"]
    retained = {row["previous_path"]: row for row in sources + inputs}
    seen = set()
    original_tree = subprocess.check_output(
        ["git", "ls-tree", "-rz", SOURCE_EDITION, "--", DAG], cwd=ROOT
    )
    for entry in original_tree.split(b"\0"):
        if entry:
            info, source = entry.decode().split("\t", 1)
            if source.lower().endswith(".lean") or source in retained:
                mode, _, oid = info.split()
                row = retained.get(source)
                if row is None or row["previous_git_blob"] != oid or index.get(row["current_path"]) != (mode, oid):
                    raise ValueError(f"Missing or changed source from {SOURCE_EDITION}: {source}")

                seen.add(source)
    if seen != retained.keys():
        raise ValueError(f"Unknown original paths: {sorted(retained.keys() - seen)}")

    for row in sources + inputs:
        path = row["current_path"]
        if not path.startswith("lean4/") or (row["kind"] == "lean-source" and not path.endswith(".lean")):
            raise ValueError(f"Invalid Lean source destination: {path}")
        body = (ROOT / path).read_bytes()
        oid = hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()
        if oid != row["previous_git_blob"] or index[path][1] != oid:
            raise ValueError(f"Retained source or proof input differs: {path}")

    checks = 0
    for manifest in sorted(RECOVERED.rglob("SHA256SUMS.txt")):
        for line in manifest.read_text().splitlines():
            digest, relative = line.split("  ", 1)
            original = (manifest.parent / relative).relative_to(ROOT).as_posix()
            path = ROOT / moves.get(original, original)
            if (manifest.parent / relative).relative_to(RECOVERED).as_posix() in CAPTURED_CATALOGS:
                data = subprocess.check_output(["git", "show", f"{CAPTURE}:{original}"], cwd=ROOT)
            else:
                data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Source digest differs in {manifest.name}: {original}")
            checks += 1
    return len(sources), checks


if __name__ == "__main__":
    count, checks = verify()
    print(f"{count} relocated Lean files and {checks} recovered-source SHA-256 entries verified.")
