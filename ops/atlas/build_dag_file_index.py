"""Build the offline DAG file index and its TSV from the Git edition used by the map."""
import argparse
import base64
from collections import defaultdict
import csv
import gzip
import io
import json
from pathlib import Path, PurePosixPath
import subprocess

from build_reconstruction_edition import embedded

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "atlas"
FIELDS = ("path", "git_mode", "git_blob", "bytes", "topic", "kind",
          "preferred_path", "same_blob_paths", "native_artifact_owners", "previous_paths")


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def file_kind(path):
    if "evidence" in path.parts or "lean_receipts" in path.parts:
        return "Evidence and data"
    if path.suffix.lower() == ".md":
        return "Markdown"
    if path.suffix.lower() in {".json", ".jsonl", ".tsv", ".csv", ".txt", ".log", ".out",
                               ".png", ".svg", ".pdf", ".npz"}:
        return "Evidence and data"
    return "Source and other files"


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from strings(item)
    elif isinstance(value, list):
        for item in value:
            yield from strings(item)


def inventory(revision):
    ledger = git("show", revision + ":dag/derivation_layout.tsv").decode()
    relocations = list(csv.DictReader(io.StringIO(ledger), delimiter="\t"))
    external = {row["current_path"] for row in relocations if row["current_path"].startswith("lean4/")}
    files = {}
    copies = defaultdict(list)
    roots = ["dag", "lean4"] if external else ["dag"]
    for entry in git("ls-tree", "-r", "-l", "-z", revision, "--", *roots).split(b"\0"):
        if not entry:
            continue
        info, name = entry.decode().split("\t", 1)
        if not name.startswith("dag/") and name not in external:
            continue
        mode, kind, oid, size = info.split()
        if kind != "blob":
            raise ValueError(f"Unexpected Git entry at {name}: {kind}")
        files[name] = (mode, oid, int(size))
        copies[oid].append(name)

    # A raw TFQM edition and independent recorded runs keep their individual source locations.
    preferred = {oid: min(paths, key=lambda path: (path.startswith("dag/derivations/tfqm/"),
                                                    path.count("/"), path))
                 for oid, paths in copies.items()}
    owners = defaultdict(set)
    dag = json.loads(git("show", revision + ":dag/derivation_dag.json"))
    for node in dag["nodes"]:
        for reference in strings(node.get("artifacts", {})):
            path = reference.partition("#")[0]
            if path in files:
                owners[path].add(node["id"])

    old = defaultdict(list)
    seen = set()
    for row in relocations:
        previous, current = row["previous_path"], row["current_path"]
        if previous in seen or previous in files or current not in files:
            raise ValueError(f"Invalid relocation: {previous} -> {current}")
        edited_markdown = row["kind"] == "relocated" and previous.endswith(".md")
        if not edited_markdown and files[current][1] != row["previous_git_blob"]:
            raise ValueError(f"Recorded bytes changed at {current}")
        old[current].append(previous)
        seen.add(previous)

    for name, (mode, oid, size) in sorted(files.items()):
        path = PurePosixPath(name)
        topic = path.parts[2] if len(path.parts) > 3 and path.parts[1] == "derivations" else "DAG registers"
        if name in external:
            topic = PurePosixPath(old[name][-1]).parts[2]
        yield (name, mode, oid, size, topic, file_kind(path), preferred[oid], len(copies[oid]),
               " ".join(sorted(owners[name])), json.dumps(old[name], ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="Git revision; defaults to the revision embedded in the atlas")
    parser.add_argument("--check", action="store_true", help="compare the files on disk to a fresh inventory")
    args = parser.parse_args()
    ref = args.revision or embedded((ATLAS / "reconstruction_map.html").read_text(), "edition")["revision"]
    revision = git("rev-parse", "--verify", ref + "^{commit}").decode().strip()
    rows = list(inventory(revision))
    stream = io.StringIO(newline="")
    csv.writer(stream, delimiter="\t", lineterminator="\n").writerows([FIELDS, *rows])
    contents = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).encode()
    template = Path(__file__).with_name("dag_file_index.html").read_text()
    html = template.replace("{{REVISION}}", revision).replace(
        "{{PAYLOAD}}", base64.b64encode(gzip.compress(contents, mtime=0)).decode())
    for filename, data in (("derivation_files.tsv", stream.getvalue()), ("derivation_files.html", html)):
        dest = ATLAS / filename
        if args.check:
            if not dest.exists() or dest.read_bytes() != data.encode():
                raise SystemExit(f"Index differs from {revision}: {dest.name}")
        else:
            dest.write_bytes(data.encode())
    print(f"{len(rows):,} tracked paths, {len({r[2] for r in rows}):,} distinct Git blobs, {revision[:12]}")


if __name__ == "__main__":
    main()
