"""Check the committed ownership register or restore a historical package into an empty directory."""

import argparse
import csv
import hashlib
import io
import json
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path, PurePosixPath

from audit import REPO, git, pinned, pinned_blobs, tree
from source_taxonomy import COHORT, COLUMNS, MAP, REGISTER, current_owner, lean_tree

PLACED_DISPOSITIONS = {
    "moved",
    "already_at_destination",
    "companion_moved",
    "already_relocated_before_this_move",
}


def placement_homes(revision):
    """Map a source moved by this placement to its recorded home.

    Revisions from before the ledger omit it. The cohort blob stays in
    ``source_blob``; the witness body is the file now at the recorded home.
    """
    try:
        text = pinned(revision, "dag/lean4_fm_placement.tsv")
    except subprocess.CalledProcessError:
        return {}
    homes = {}
    for line in text.splitlines()[1:]:
        parts = line.split("\t")
        if len(parts) < 4:
            continue
        source, dest, _blob, disposition = parts[:4]
        if disposition in PLACED_DISPOSITIONS and source != dest:
            homes[source] = dest
    return homes


def verified_edition(revision):
    table = csv.DictReader(io.StringIO(pinned(revision, REGISTER.relative_to(REPO))), delimiter="\t")
    if tuple(table.fieldnames or ()) != COLUMNS:
        raise ValueError("Unexpected Lean taxonomy columns")
    sources = lean_tree(COHORT, "lean4")
    current = lean_tree(revision, "fm/lean", "lean4")
    if any(p.startswith("lean4/") and p not in sources for p in current):
        raise ValueError("New lean4 source outside the reviewed cohort")
    aliases = json.loads(pinned(revision, MAP))
    placed = placement_homes(revision)
    peers = defaultdict(set)
    for path, blob in current.items():
        peers[blob].add(path)
    historical = {}
    entries = {}
    directories = defaultdict(set)
    for folder in git("ls-tree", "-drz", "--name-only", revision, "--", "fm/lean").decode().split("\0"):
        if folder:
            directories[folder.casefold()].add(folder)
    plans = {}
    for row in table:
        source = row["source"]
        if source in entries or row["source_blob"] != sources.get(source):
            raise ValueError(f"Duplicate source or wrong original Git blob: {source}")
        if row["placement"] == "removed_external_archive":
            home = row["current_home"]
            # The relocation map can still name an earlier path. This row records that
            # the Archive copy itself is no longer in the tree.
            if (not home.startswith("fm/lean/Archive/") or not home.endswith(".lean") or home in current):
                raise ValueError(f"Removed archive source must be an absent Archive path: {source} -> {home}")
            listed = "|".join(sorted(peers.get(row["current_blob"], set())))
            if listed != row["other_exact_sources"]:
                raise ValueError(f"Incorrect duplicate-body inventory: {source}")
            if row["disposition"] == "preserve_historical":
                if historical.setdefault(sources[source], home) != home:
                    raise ValueError(f"Inconsistent historical owner: {source} -> {home}")
            plan = row["proposed_home"]
            location = PurePosixPath(plan)
            if (location.parts[:2] != ("fm", "lean") or ".." in location.parts or "\\" in plan
                    or location.as_posix() != plan or location.suffix != ".lean"):
                raise ValueError(f"Invalid proposed home: {plan}")
            for parent in location.parents:
                names = directories[str(parent).casefold()]
                names.add(str(parent))
                if len(names) != 1:
                    raise ValueError(f"Case collision in proposed home: {sorted(names)}")
            if row["proposed_existing_blob"] != current.get(plan, ""):
                raise ValueError(f"Incorrect existing edition at proposed home: {plan}")
            entries[source] = row
            continue
        witness = sources[source]
        recorded_home = aliases.get(source, source)
        if source in placed and recorded_home != source and recorded_home in current:
            witness = current[recorded_home]
        home = current_owner(source, witness, current, aliases)
        if home != row["current_home"] or current[home] != row["current_blob"]:
            raise ValueError(f"Incorrect canonical source: {source} -> {home}")
        listed = "|".join(sorted(peers[current[home]] - {home}))
        if listed != row["other_exact_sources"]:
            raise ValueError(f"Incorrect duplicate-body inventory: {source}")
        if len(peers[current[home]]) > 2:
            raise ValueError(f"Cohort source has three or more physical copies: {source}")
        if row["disposition"] == "preserve_historical":
            if (not home.startswith("fm/lean/") or peers[current[home]] != {home}
                    or historical.setdefault(sources[source], home) != home):
                raise ValueError(f"Inconsistent historical owner: {source} -> {home}")
        plan = row["proposed_home"]
        location = PurePosixPath(plan)
        if (location.parts[:2] != ("fm", "lean") or ".." in location.parts or "\\" in plan
                or location.as_posix() != plan or location.suffix != ".lean"):
            raise ValueError(f"Invalid proposed home: {plan}")
        for parent in location.parents:
            names = directories[str(parent).casefold()]
            names.add(str(parent))
            if len(names) != 1:
                raise ValueError(f"Case collision in proposed home: {sorted(names)}")
        if plans.setdefault(plan.casefold(), (plan, current[home])) != (plan, current[home]):
            raise ValueError(f"Distinct source editions assigned the same future path: {plan}")
        if row["proposed_existing_blob"] != current.get(plan, ""):
            raise ValueError(f"Incorrect existing edition at proposed home: {plan}")
        entries[source] = row
    if entries.keys() != sources.keys():
        raise ValueError("Taxonomy omits sources from the reviewed edition")
    for path, data in pinned_blobs(COHORT, set(sources)):
        if hashlib.sha256(data).hexdigest() != entries[path]["source_sha256"]:
            raise ValueError(f"Incorrect original SHA-256: {path}")
    return entries


def export(revision, entries, prefix, destination):
    """Recreate the selected cohort directory with its original module identities and package files."""
    part = PurePosixPath(prefix)
    if part.as_posix() != prefix or part.parts[:1] != ("lean4",) or ".." in part.parts:
        raise ValueError("Choose a repository-relative directory under lean4")
    if destination.exists():
        raise ValueError(f"Output directory already exists: {destination}")
    files = {p: (mode, oid) for p, mode, _, oid in tree(COHORT, prefix) if p.startswith(prefix + "/")}
    if not files:
        raise ValueError(f"No files under {prefix} in the source edition")
    # Resolve maintained source bodies through the register. Package descriptions and
    # companions belong to the recorded edition, including their executable bits.
    inputs = defaultdict(dict)
    for path, (mode, blob) in files.items():
        if mode not in ("100644", "100755"):
            raise ValueError(f"Unsupported historical file mode at {path}: {mode}")
        row = entries.get(path)
        ref, owner = COHORT, path
        if (row and blob == row["current_blob"]
                and row.get("placement") != "removed_external_archive"):
            ref, owner = revision, row["current_home"]
        inputs[ref].setdefault(owner, []).append(path)
    with tempfile.TemporaryDirectory(dir=destination.parent) as scratch:
        staging = Path(scratch) / "package"
        for ref, owners in inputs.items():
            for owner, data in pinned_blobs(ref, set(owners)):
                blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                for original in owners[owner]:
                    mode, expected = files[original]
                    if blob != expected:
                        raise ValueError(f"Historical content mismatch: {original}")
                    file = staging / PurePosixPath(original).relative_to(part)
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(data)
                    file.chmod(0o755 if mode == "100755" else 0o644)
        staging.rename(destination)
    return len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="revision with the current source register")
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("check")
    replay = actions.add_parser("export")
    replay.add_argument("prefix", help="original package directory, e.g. lean4/Tfqm")
    replay.add_argument("destination", type=Path, help="new directory under an existing parent")
    args = parser.parse_args()
    revision = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").decode().strip()
    entries = verified_edition(revision)
    if args.action == "export":
        print(f"Restored {export(revision, entries, args.prefix, args.destination)} files from {COHORT}")
    else:
        print(f"Verified {len(entries)} source identities, owners and duplicate sets at {revision}")


if __name__ == "__main__":
    main()
