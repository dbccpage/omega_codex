"""Package the wall editions and all indexed DAG files for offline browsing."""
import argparse
import csv
import io
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import tempfile
import zipfile

from build_reconstruction_edition import embedded

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "atlas"
READ_ME = """Open atlas/reconstruction_wall.svg for the 36 × 24 inch overview.
Open atlas/reconstruction_map.html for the interactive graph and priced steps.
Open atlas/derivation_files.html to search the complete DAG by current or earlier path.
The PDF files print at their native page size. Extract the whole ZIP before opening it.
Every DAG file is included. GitHub links open the pinned repository sources.
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    edition = embedded((ATLAS / "reconstruction_map.html").read_text(), "edition")["revision"]
    timestamp = subprocess.check_output(["git", "show", "-s", "--format=%ct", edition], cwd=ROOT)
    date = datetime.fromtimestamp(int(timestamp), timezone.utc).timetuple()[:6]

    def write(archive, name, data, mode=0o100644):
        info = zipfile.ZipInfo(name, date_time=date)
        info.create_system = 3
        info.external_attr = mode << 16
        archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)

    with (ATLAS / "derivation_files.tsv").open(newline="") as f:
        files = {r["path"]: (r["git_mode"], r["git_blob"]) for r in csv.DictReader(f, delimiter="\t")}
    readme = READ_ME
    sources = {"lean-toolchain", "lean4/WitnessedDifference/FiniteHostPrinciples.lean"}
    relocated = {path for path in files if path.startswith("lean4/")}
    sources.update(relocated)
    if "dag/derivations/owe_05_occurrence_license/edge_without_nodes/lean.json" in files:
        sources.update(("lean4/WitnessedDifference/EdgeWithoutNodes.lean", "lean4/IncidenceIdentity.lean"))
    queue = "dag/derivations/integration/grade_one_agent_1/queue.tsv"
    if queue in files:
        contents = subprocess.check_output(["git", "show", f"{edition}:{queue}"], cwd=ROOT, text=True)
        for row in csv.DictReader(io.StringIO(contents), delimiter="\t"):
            if row.get("rust_tests"):
                sources.add(row["lean_module"])
                sources.update(spec.split("#", 1)[0] for spec in row["rust_tests"].split(" | "))
    paired_index = "dag/derivations/integration/grade_one_agent_1/paired/README.md"
    if paired_index in files:
        readme += f"Open {paired_index} for the 62 rows, their Lean sources, Rust tests and receipts.\n"
    roots = {"dag"} | {path.split("/", 1)[0] for path in sources}
    items = subprocess.check_output(["git", "ls-tree", "-rz", edition, "--", *sorted(roots)], cwd=ROOT)
    entries = {}
    for row in items.split(b"\0"):
        if row:
            fields, name = row.decode().split("\t", 1)
            if not name.startswith("dag/") and name not in sources:
                continue
            mode, kind, oid = fields.split()
            if kind != "blob":
                raise ValueError(f"Expected a file at {name}")
            entries[name] = mode, oid
    if {p: entry for p, entry in entries.items() if p.startswith("dag/") or p in relocated} != files:
        raise ValueError("The file TSV and the pinned DAG tree differ")

    missing = sources - entries.keys()
    if missing:
        raise ValueError(f"Missing pinned source files: {sorted(missing)}")
    with tempfile.TemporaryDirectory(dir=args.output.parent) as temp:
        candidate = Path(temp) / "atlas.zip"
        with zipfile.ZipFile(candidate, "w") as archive:
            for file in sorted([*ATLAS.glob("reconstruction_*"), ATLAS / "derivation_files.html",
                                ATLAS / "derivation_files.tsv"]):
                if file.is_file() and file.suffix in {".html", ".svg", ".pdf", ".tsv"}:
                    write(archive, "atlas/" + file.name, file.read_bytes())
            write(archive, "Open the wall map.txt", readme.encode())
            with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE) as objects:
                for path, (mode, oid) in entries.items():
                    objects.stdin.write(oid.encode() + b"\n")
                    objects.stdin.flush()
                    header = objects.stdout.readline().split()
                    if len(header) != 3 or header[:2] != [oid.encode(), b"blob"]:
                        raise ValueError(f"Could not read pinned file at {path}")
                    data = objects.stdout.read(int(header[2]))
                    if len(data) != int(header[2]) or objects.stdout.read(1) != b"\n":
                        raise ValueError(f"Incomplete Git blob for {path}")
                    write(archive, path, data, int(mode, 8))
                objects.stdin.close()
                if objects.wait():
                    raise RuntimeError("git cat-file failed")
        with zipfile.ZipFile(candidate) as archive:
            bad = archive.testzip()
            if bad:
                raise ValueError(f"ZIP verification failed at {bad}")
        candidate.replace(args.output)
    print(f"{len(files):,} DAG files from {edition[:12]} included in {args.output}")


if __name__ == "__main__":
    main()
