"""Check the U0/U1 review register. Pass --github to compare with the pinned upstream trees."""
import argparse
import hashlib
import json
from datetime import date
from pathlib import Path, PurePosixPath
import re
import subprocess

import yaml


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FOLDERS = ("lean4/Derivation", "research")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def github_tree(revision, folders):
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", f"repos/dbccpage/19L57G1/{path}"]))

    def tree(oid, recursive=False):
        data = api(f"git/trees/{oid}" + ("?recursive=1" if recursive else ""))
        require(not data["truncated"], f"GitHub truncated tree {oid}")
        return data["tree"]

    top = api(f"git/commits/{revision}")["tree"]["sha"]
    paths = {}
    for folder, metadata in folders.items():
        oid = top
        for component in folder.split("/"):
            oid = next(r["sha"] for r in tree(oid) if r["path"] == component and r["type"] == "tree")
        require(oid == metadata["tree"], f"Tree changed for {folder} at {revision}")
        paths.update({folder + "/" + r["path"]: r["sha"] for r in tree(oid, recursive=True)
                      if r["type"] == "blob" and r["path"].endswith(".lean")})
    return paths


def local_path(path):
    p = PurePosixPath(path)
    require(p.as_posix() == path and p.parts[:3] in {("fm", "lean", "U0"), ("fm", "lean", "U1")}
            and ".." not in p.parts and "\\" not in path and p.suffix == ".lean", f"Invalid landing {path}")
    return p


def check(data, online=False):
    require(data["schema"] == 1 and re.fullmatch("[0-9a-f]{40}", data["revision"]), "Invalid source pin")
    require(data["repository"] == "https://github.com/dbccpage/19L57G1", "Unexpected upstream repository")
    folders = {row["path"]: row for row in data["trees"]}
    require(set(folders) == set(FOLDERS) and len(data["trees"]) == len(folders), "Unexpected collections")
    rows = data["files"]
    files = {row["source_path"]: row["blob"] for row in rows}
    require(len(files) == len(rows), "Repeated source path")
    for path, blob in files.items():
        require(path.endswith(".lean") and any(path.startswith(f + "/") for f in FOLDERS)
                and ".." not in PurePosixPath(path).parts and re.fullmatch("[0-9a-f]{40}", blob),
                f"Invalid source row {path}")
    for folder, meta in folders.items():
        items = sorted((p, b) for p, b in files.items() if p.startswith(folder + "/"))
        digest = hashlib.sha256("".join(f"{p}\0{b}\n" for p, b in items).encode()).hexdigest()
        require((len(items), digest) == (meta["lean_files"], meta["path_blob_sha256"]),
                f"Source set differs for {folder}")
    former = {}
    for row in rows:
        path = row["source_path"]
        bit = row["reviewed"]
        require(type(bit) is int and bit in (0, 1), f"Invalid review bit for {path}")
        require(isinstance(row["landings"], list), f"Missing landing list for {path}")
        if not bit:
            require(row["reviewer_username"] is None and row["review_date"] is None and not row["landings"],
                    f"Queued source carries a review or landing: {path}")
            continue
        require(isinstance(row["reviewer_username"], str) and row["reviewer_username"].strip(),
                f"Missing reviewer for {path}")
        require(date.fromisoformat(row["review_date"]).isoformat() == row["review_date"], f"Invalid review date for {path}")
        decision = row["decision"]
        require(bool(row["landings"]) == (decision != "reviewed_without_use"), f"Inconsistent landing decision for {path}")
        if "provider" in row:
            provider = PurePosixPath(row["provider"])
            require(provider.parts[:2] == ("fm", "lean") and ".." not in provider.parts
                    and provider.suffix == ".lean" and provider.as_posix() == row["provider"]
                    and "\\" not in row["provider"] and (ROOT / provider).is_file(),
                    f"Invalid Lean provider for {path}")
        for entry in row["landings"]:
            dest = local_path(entry["path"])
            require(entry["file"] == dest.name, f"Landing name differs for {dest}")
            if "at" in entry:
                former.setdefault(entry["at"], set()).add(str(dest))
            else:
                require(ROOT.joinpath(*dest.parts).is_file(), f"Missing landing {dest}")
            if entry["kind"] == "consumer":
                require(entry.get("proof") and entry.get("uses"), f"Missing use evidence for {dest}")
            else:
                require(entry["kind"] == "definition", f"Unknown landing kind for {dest}")
            if "former_path" in entry:
                former.setdefault(data["former_paths_at"], set()).add(str(local_path(entry["former_path"])))
    for commit, paths in former.items():
        require(re.fullmatch("[0-9a-f]{40}", commit), f"Invalid historical revision {commit}")
        tree = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", commit,
                                        "--", "fm/lean/U0", "fm/lean/U1"], cwd=ROOT).decode().splitlines()
        require(paths.issubset(tree), f"Former locations missing from pinned tree: {paths.difference(tree)}")
    if online:
        require(files == github_tree(data["revision"], folders), "Rows differ from the pinned upstream Git trees")
    print(f"{len(files)} sources, {sum(r['reviewed'] for r in rows)} reviewed, "
          f"{sum(bool(r['landings']) for r in rows)} with U0/U1 landings")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--github", action="store_true", help="use gh to verify the full path/blob sets at the pin")
    check(yaml.safe_load((HERE / "source_inventory.yaml").read_bytes()), parser.parse_args().github)
