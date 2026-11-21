"""Regenerate the map, file inventory, browser exports, and printable atlas together."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

from build_reconstruction_edition import embedded

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(script, *args, env=None):
    subprocess.run([sys.executable, "-B", str(HERE / script), *args], cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="committed DAG revision; defaults to the map's current edition")
    parser.add_argument("--zip", type=Path, help="also write a complete offline wall atlas to this path")
    args = parser.parse_args()
    revision = args.revision or embedded((ROOT / "atlas/reconstruction_map.html").read_text(), "edition")["revision"]
    run("build_reconstruction_edition.py", "--revision", revision)
    run("build_dag_file_index.py")
    run("export_reconstruction.py")
    epoch = subprocess.check_output(["git", "show", "-s", "--format=%ct", revision], cwd=ROOT, text=True).strip()
    run("build_wall_map.py", env={**os.environ, "SOURCE_DATE_EPOCH": epoch})
    run("build_dag_file_index.py", "--check")
    run("export_reconstruction.py", "--check")
    if args.zip:
        run("package_wall_atlas.py", str(args.zip.resolve()))


if __name__ == "__main__":
    main()
