"""Read-only adversarial review of an Omega Lean migration Git tree."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

DIRECTORY = "operations/tfqm_lean_migration/"
MANIFEST = DIRECTORY + "checkpoint.jsonl"
SOURCE_COMMIT = "be848a5c3858ec1babe9201464bfc3cb66a2413a"
SOURCE_TREE = "d2e4181866fd91606ba94e55da1aae02786d05f2"
PREFIX = "lean4/tfqm/"
SCAFFOLD = {MANIFEST, DIRECTORY + "README.md", DIRECTORY + "run.py", DIRECTORY + "review.py"}


class Rejected(Exception):
    pass


def check(test, message):
    if not test:
        raise Rejected(message)


def git(repo, *args):
    proc = subprocess.run(["git", "-C", str(repo), "--no-replace-objects",
                           "--literal-pathspecs", *args], capture_output=True)
    check(proc.returncode == 0, f"git {args[0]} failed: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


def entries(repo, tree, *paths):
    raw = git(repo, "ls-tree", "-rz", tree, "--", *paths)
    for item in raw.split(b"\0"):
        if item:
            meta, name = item.split(b"\t", 1)
            mode, kind, oid = meta.decode("ascii").split()
            yield name.decode("utf-8"), (mode, kind, oid)


def raw_diff(repo, left, right):
    parts = git(repo, "diff-tree", "--no-commit-id", "--no-renames", "--no-ext-diff",
                "-r", "--raw", "--no-abbrev", "-z", left, right, "--").split(b"\0")
    check(parts.pop() == b"" and len(parts) % 2 == 0, "malformed raw Git diff")
    return {name.decode(): meta.decode().strip(":").split()
            for meta, name in zip(parts[::2], parts[1::2])}


def unique_fields(pairs):
    obj = dict(pairs)
    check(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def manifest(repo, tree):
    listing = dict(entries(repo, tree, MANIFEST))
    check(MANIFEST in listing, f"checkpoint missing in {tree}")
    mode, kind, oid = listing[MANIFEST]
    check((mode, kind) == ("100644", "blob"), "checkpoint is not a regular 100644 blob")
    data = git(repo, "cat-file", "blob", oid)
    check(data.endswith(b"\n"), "checkpoint must end in a newline")
    lines = data[:-1].split(b"\n")
    objects = [json.loads(line, object_pairs_hook=unique_fields) for line in lines]
    check(all(type(v) is dict for v in objects), "expected an object on each checkpoint line")
    return data, objects[0], objects[1:]


def reconstructed_tree(rows):
    tree = {}
    for name, (mode, kind, oid) in rows:
        bucket = tree
        for part in name.split("/")[:-1]:
            bucket = bucket.setdefault(part.encode(), {})
        leaf = name.rsplit("/", 1)[-1].encode()
        check(leaf not in bucket, f"duplicate path {name}")
        check(kind == "blob", f"non-blob migration source {name}")
        bucket[leaf] = (mode.encode(), bytes.fromhex(oid))

    def digest(branch):
        chunks = []
        for name, value in sorted(branch.items(), key=lambda pair: pair[0] + (b"/" if isinstance(pair[1], dict) else b"")):
            mode, oid = (b"40000", digest(value)) if isinstance(value, dict) else value
            chunks.extend((mode, b" ", name, b"\0", oid))
        data = b"".join(chunks)
        return hashlib.sha1(b"tree " + str(len(data)).encode() + b"\0" + data).digest()

    return digest(tree).hex()


def review(opts):
    repo, source = opts.repo, opts.source
    target = opts.final or opts.tree
    check(re.fullmatch(r"[0-9a-f]{40}", target or ""), "pass an exact target object ID")
    if opts.final:
        check(git(repo, "cat-file", "-t", target).strip() == b"commit", "final target must be a commit")
    else:
        check(re.fullmatch(r"[0-9a-f]{40}", opts.parent or ""), "pass an exact parent commit")
        check(git(repo, "cat-file", "-t", opts.parent).strip() == b"commit", "parent must be a commit")
        check(git(repo, "cat-file", "-t", target).strip() == b"tree", "candidate must be a tree")
    data, header, records = manifest(repo, target)
    base = header.get("destination_base")
    check(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base), "invalid destination base")
    expected = dict(source_commit=SOURCE_COMMIT, source_tree=SOURCE_TREE, destination_base=base,
                    batch_size=5, source_paths=3110, destination_prefix=PREFIX)
    check(header == expected and type(header["batch_size"]) is int and type(header["source_paths"]) is int,
          "checkpoint header differs from the pinned migration")
    git(repo, "merge-base", "--is-ancestor", base, opts.final or opts.parent)
    check(git(source, "rev-parse", SOURCE_COMMIT + ":lean4").decode().strip() == SOURCE_TREE,
          "source commit does not contain the pinned lean4 subtree")
    src = sorted(entries(source, SOURCE_TREE), key=lambda row: row[0].encode())
    check(len(src) == expected["source_paths"], "incorrect source inventory count")
    check(len(records) <= len(src) and len(records) % 5 == 0, "incomplete or overlong batch")
    if opts.final:
        check(len(records) == len(src), "final checkpoint does not cover every source")
        changes = raw_diff(repo, base, target)
        start = 0
    else:
        old, prev_header, prev = manifest(repo, opts.parent)
        check(header == prev_header and data.startswith(old), "checkpoint is not a byte-preserving append")
        start = len(prev)
        check(len(records) - start == 5, "checkpoint must append exactly five rows")
        changes = raw_diff(repo, opts.parent, target)
        check(MANIFEST in changes and changes[MANIFEST][-1] == "M", "checkpoint is not modified")
    needed = {entry for _, entry in src}
    placements = defaultdict(list)
    for name, entry in entries(repo, base):
        if entry in needed:
            placements[entry].append(name)
    additions = set()
    seen = set()
    resolved = []
    # Previous batches are immutable under the raw diff guard. Final mode verifies all destinations.
    paths = [r.get("destination") for r in records[start:]]
    check(all(isinstance(p, str) and p for p in paths), "missing destination path")
    current = dict(entries(repo, target, *paths)) if not opts.final else dict(entries(repo, target))
    for i, (record, (rel, entry)) in enumerate(zip(records, src), 1):
        check(entry[1] == "blob" and entry[0] == "100644", f"unexpected source mode or type: {rel}")
        choices = placements.get(entry, [])
        preferred = "lean4/" + rel
        destination = (min(choices, key=lambda p: (p != preferred, not p.startswith("lean4/"), p.encode()))
                       if choices else PREFIX + rel)
        action = "reused" if choices else "added"
        wanted = dict(source=rel, destination=destination, mode=entry[0], blob=entry[2], action=action)
        check(record == wanted, f"row {i} ({rel}) differs from independent mapping: expected {wanted!r}")
        check(destination not in seen, f"duplicate mapped destination {destination}")
        seen.add(destination)
        if i > start:
            check(current.get(destination) == entry, f"wrong staged mode/type/blob: {destination}")
            resolved.append((rel, current[destination]))
            if action == "added":
                additions.add(destination)
                check(changes.get(destination) == ["000000", entry[0], "0"*40, entry[2], "A"],
                      f"expected a new file with exact source mode and bytes: {destination}")
    allowed = SCAFFOLD if opts.final else {MANIFEST}
    extras = set(changes) - additions - allowed
    check(not extras, f"unexpected candidate changes: {sorted(extras)[:10]}")
    if opts.final:
        for name in set(changes) & SCAFFOLD:
            check(changes[name][-1] == "A" and changes[name][1] == "100644",
                  f"scaffold overwrites or removes a base entry: {name}")
        check(reconstructed_tree(resolved) == SOURCE_TREE, "reconstructed source tree hash differs")
    print(json.dumps(dict(outcome="pass", reviewed=len(records)-start, total=len(records),
                          added=len(additions), reused=len(records)-start-len(additions),
                          object=target, **({"reconstructed_source_tree": SOURCE_TREE} if opts.final else {}))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--parent")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--tree")
    group.add_argument("--final")
    opts = parser.parse_args()
    try:
        review(opts)
    except (Rejected, OSError, ValueError, TypeError, KeyError) as e:
        sys.exit(f"REJECTED: {e}")
