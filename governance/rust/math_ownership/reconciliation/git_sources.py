"""Immutable inputs for reconciling the published Rust ownership cohort."""
import io
import json
import subprocess
import tomllib
from functools import cache
from pathlib import Path

from governance.rust.math_ownership import census

SCOPE = "code/rust"
LEDGER = "governance/rust/math_ownership"
EDITION = "04fe9b49989234943217f66f6bce4161f8a283e0"
SOURCE = "7476249951e35f05f5bc57f286dc2e1bf52335ae"
FIRST_MOVE = "50695f2cdd311303c80e24ff7de787dd97e2fde1"
SECOND_MOVE = "6220b970b23aea42dbfe83d768084a74b8aed073"
FIRST_CRATES = ("finite_probability", "homology", "homotopy_type_theory", "lie_theory",
                "linear_algebra", "operad_theory", "sheaf_theory")


def git(*args, data=None):
    return subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE, check=True).stdout


def revision(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


@cache
def ancestor(older, newer):
    status = subprocess.run(["git", "merge-base", "--is-ancestor", older, newer]).returncode
    if status not in (0, 1):
        raise ValueError(f"Cannot verify history between {older} and {newer}")
    return status == 0


def document(rev, path):
    return git("show", f"{rev}:{path}")


@cache
def tree(rev, directory=SCOPE):
    result = {}
    for record in git("ls-tree", "-rz", rev, "--", directory).split(b"\0"):
        if not record:
            continue
        info, raw = record.split(b"\t", 1)
        path = raw.decode()
        if not (path.endswith(".rs") or Path(path).name in ("Cargo.toml", "Cargo.lock")):
            continue
        mode, kind, oid = info.split()
        if kind != b"blob" or mode not in (b"100644", b"100755"):
            raise ValueError(f"Expected regular tracked source at {rev}:{path}")
        result[path] = oid.decode()
    return result


def read_blobs(oids):
    ids = sorted(set(oids))
    raw = io.BytesIO(git("cat-file", "--batch", data="".join(i + "\n" for i in ids).encode()))
    blobs = {}
    for oid in ids:
        actual, kind, size = raw.readline().split()
        if actual.decode() != oid or kind != b"blob":
            raise ValueError(f"Expected Git blob {oid}")
        data = raw.read(int(size))
        if len(data) != int(size) or raw.read(1) != b"\n":
            raise ValueError(f"Incomplete Git blob {oid}")
        blobs[oid] = data
    return blobs


def historical_rows():
    progress = json.loads(document(EDITION, f"{LEDGER}/review_progress.json"))
    raw = document(EDITION, f"{LEDGER}/ownership.jsonl")
    if progress["source_revision"] != SOURCE or census.digest(raw) != progress["ownership_sha256"]:
        raise ValueError("Published inspection binding differs from its source or ledger")
    rows = [json.loads(line) for line in raw.splitlines()]
    if len(rows) != progress["reviewed"] or len({r["file_id"] for r in rows}) != len(rows):
        raise ValueError("Incomplete historical file identity set")
    paths = {r["path"] for r in rows}
    if len(paths) != len(rows) or paths != {p for p in tree(SOURCE) if p.endswith(".rs")}:
        raise ValueError("Historical Rust tree differs from the published cohort")
    return rows, progress


def package_name(rev, directory):
    manifest = document(rev, directory + "/Cargo.toml")
    return tomllib.loads(manifest.decode())["package"]["name"]


def moved_paths(target):
    """Verify removal and addition in the same commit before considering a reused name."""
    table = document(SECOND_MOVE, f"{SCOPE}/math/directory_moves.tsv").decode().splitlines()
    groups = {
        FIRST_MOVE: [(f"{SCOPE}/{name}", f"{SCOPE}/math/{name}") for name in FIRST_CRATES],
        SECOND_MOVE: [line.split("\t") for line in table[1:]],
    }
    moves = {}
    for commit, directories in groups.items():
        if not ancestor(commit, target):
            continue
        before, after = tree(commit + "^"), tree(commit)
        for src, dst in directories:
            # The spine was a module of the kernels crate. Its move is in the TSV.
            if src != f"{SCOPE}/spine" and package_name(commit + "^", src) != package_name(commit, dst):
                raise ValueError(f"Package changed across registered directory move {src}")
            for path in tree(SOURCE):
                if not path.endswith(".rs") or not path.startswith(src + "/"):
                    continue
                dest = dst + path[len(src):]
                if (path not in before or path in after or dest in before or dest not in after
                        or path in moves):
                    raise ValueError(f"Unverified directory move at {commit}: {path} -> {dest}")
                moves[path] = (dest, commit)
    return moves
