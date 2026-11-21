#!/usr/bin/env python3
"""Checkpoint the pinned TFQM Lean tree in five-path commits."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
DIRECTORY = "operations/tfqm_lean_migration"
MANIFEST = f"{DIRECTORY}/checkpoint.jsonl"
BRANCH = "codex/tfqm-lean-migration"
REF = f"refs/heads/{BRANCH}"
REMOTE_REF = f"refs/remotes/origin/{BRANCH}"
SOURCE_COMMIT = "be848a5c3858ec1babe9201464bfc3cb66a2413a"
SOURCE_TREE = "d2e4181866fd91606ba94e55da1aae02786d05f2"
TOTAL = 3110
BATCH = 5
PREFIX = "lean4/tfqm/"
RETRY = 75
EXERCISE = 86


class InvalidMigration(Exception):
    pass


class RemoteFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise InvalidMigration(message)


def git(repository, *arguments, data=None, environment=None, network=False):
    run = subprocess.run(
        ["git", "-C", str(repository), *arguments],
        input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=environment,
        timeout=90 if network else None,
    )
    if run.returncode:
        detail = run.stderr.decode(errors="replace").strip()
        failure = RemoteFailure if network else InvalidMigration
        raise failure(f"git {arguments[0]}: {detail or run.returncode}")
    return run.stdout


def object_id(repository, ref):
    return git(repository, "rev-parse", "--verify", ref).decode().strip()


def ref_or_none(repository, ref):
    try:
        return object_id(repository, ref)
    except InvalidMigration:
        return None


def inventory(repository, revision):
    entries = {}
    for row in git(repository, "ls-tree", "-rz", revision).split(b"\0"):
        if row:
            metadata, name = row.split(b"\t", 1)
            mode, kind, blob = metadata.decode().split()
            entries[name.decode()] = (mode, kind, blob)
    return entries


def records(repository, revision):
    data = git(repository, "show", f"{revision}:{MANIFEST}")
    header, *rows = (json.loads(line) for line in data.splitlines())
    return data, header, rows


def write_blob(repository, data):
    return git(repository, "hash-object", "-w", "--stdin", data=data).decode().strip()


def push(repository, commit):
    git(repository, "push", "origin", f"{commit}:{REF}", network=True)


def audit(repository, source, *arguments):
    subprocess.run(
        [sys.executable, str(HERE / "review.py"), "--repo", str(repository),
         "--source", str(source), *arguments],
        check=True,
    )


def checkpoint(repository, source):
    """Resolve the remote boundary and at most one reviewed local commit."""
    git(repository, "fetch", "--no-tags", "origin", f"{REF}:{REMOTE_REF}", network=True)
    remote = object_id(repository, REMOTE_REF)
    local = ref_or_none(repository, REF)
    if local is None:
        git(repository, "update-ref", REF, remote, "0" * 40)
        local = remote
    if local != remote:
        ancestry = git(repository, "rev-list", "--parents", "-1", local).decode().split()
        require(ancestry == [local, remote],
                f"Local migration branch {local} does not extend remote {remote} by one commit")
        audit(repository, source, "--parent", remote, "--tree",
              object_id(repository, f"{local}^{{tree}}"))
        push(repository, local)
        print(f"Recovered and pushed reviewed commit {local}", flush=True)
    else:
        _, _, rows = records(repository, remote)
        if rows:
            audit(repository, source, "--parent", object_id(repository, f"{remote}^"),
                  "--tree", object_id(repository, f"{remote}^{{tree}}"))
            print(f"Rechecked remote checkpoint at {len(rows)} paths", flush=True)
    return local


def plan(source_entries, baseline):
    existing = {}
    for name, entry in baseline.items():
        existing.setdefault(entry, []).append(name)
    for choices in existing.values():
        choices.sort(key=lambda name: (not name.startswith("lean4/"), name.encode()))

    planned = []
    destinations = set()
    folded_baseline = {name.casefold() for name in baseline}
    require(not any(p == PREFIX.rstrip("/") or p.startswith(PREFIX) for p in baseline),
            f"Expected {PREFIX} to be available at the destination base")
    for source in sorted(source_entries, key=str.encode):
        entry = source_entries[source]
        mode, kind, blob = entry
        require(kind == "blob" and mode in ("100644", "100755"), f"Unsupported entry {source}")
        same_name = f"lean4/{source}"
        candidates = existing.get(entry, [])
        if baseline.get(same_name) == entry:
            destination = same_name
        else:
            destination = candidates[0] if candidates else PREFIX + source
        action = "reused" if candidates else "added"
        if action == "added":
            require(destination.casefold() not in folded_baseline,
                    f"Case-insensitive collision at {destination}")
        require(destination.casefold() not in destinations,
                f"More than one source path resolves to {destination}")
        destinations.add(destination.casefold())
        planned.append(dict(source=source, destination=destination, mode=mode,
                            blob=blob, action=action))
    return planned


def stage_batch(repository, source, parent, manifest, batch):
    with tempfile.TemporaryDirectory(prefix="tfqm-lean-index-") as scratch:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(scratch) / "index"))
        git(repository, "read-tree", parent, environment=env)
        updates = []
        for row in batch:
            if row["action"] == "added":
                data = git(source, "cat-file", "blob", row["blob"])
                require(write_blob(repository, data) == row["blob"], f"Blob changed: {row['source']}")
                updates.append((row["mode"], row["blob"], row["destination"]))
        lines = b"".join((json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n").encode()
                         for row in batch)
        updates.append(("100644", write_blob(repository, manifest + lines), MANIFEST))
        index_info = b"".join(f"{mode} {blob}\t{destination}".encode() + b"\0"
                              for mode, blob, destination in updates)
        git(repository, "update-index", "-z", "--index-info", data=index_info, environment=env)
        tree = git(repository, "write-tree", environment=env).decode().strip()

    audit(repository, source, "--parent", parent, "--tree", tree)
    return tree


def crash_for_exercise(message):
    print(message, flush=True)
    os._exit(EXERCISE)


def transfer(args):
    repository, source = args.repo.resolve(), args.source.resolve()
    lock_path = Path(git(repository, "rev-parse", "--absolute-git-dir").decode().strip())
    with (lock_path / "tfqm-lean-migration.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(object_id(source, f"{SOURCE_COMMIT}:lean4") == SOURCE_TREE,
                "Pinned TFQM tree differs from the requested tree")
        entries = inventory(source, SOURCE_TREE)
        require(len(entries) == TOTAL, f"Source contains {len(entries)} paths")
        parent = checkpoint(repository, source)
        manifest, header, done = records(repository, parent)
        require(header == dict(source_commit=SOURCE_COMMIT, source_tree=SOURCE_TREE,
                               source_paths=TOTAL, batch_size=BATCH,
                               destination_base=header["destination_base"],
                               destination_prefix=PREFIX), "Unrecognized checkpoint header")
        planned = plan(entries, inventory(repository, header["destination_base"]))
        require(len(done) % BATCH == 0 and done == planned[:len(done)], "Checkpoint is inconsistent")
        added = sum(row["action"] == "added" for row in planned)
        print(f"Planned {TOTAL} paths: {added} additions and {TOTAL - added} exact reuses", flush=True)

        for index in range(len(done), TOTAL, BATCH):
            batch = planned[index:index + BATCH]
            tree = stage_batch(repository, source, parent, manifest, batch)
            number = index // BATCH + 1
            message = (f"Transfer TFQM Lean paths {index + 1:04d}–{index + BATCH:04d}\n\n"
                       f"Verified batch {number}/{TOTAL // BATCH} against {SOURCE_TREE}.\n")
            commit = git(repository, "commit-tree", tree, "-p", parent, data=message.encode())
            commit = commit.decode().strip()
            git(repository, "update-ref", REF, commit, parent)
            if args.exercise_restart and number == 1:
                crash_for_exercise("Restart exercise: interrupted after local commit, before push")
            push(repository, commit)
            print(f"Pushed batch {number}/{TOTAL // BATCH} {commit}", flush=True)
            if args.exercise_restart and number == 2:
                crash_for_exercise("Restart exercise: interrupted after push, before next batch")
            parent = commit
            manifest, _, _ = records(repository, parent)
        audit(repository, source, "--final", parent)


def supervisor(args):
    worker = [sys.executable, str(Path(__file__).resolve()), "--worker",
              "--repo", str(args.repo), "--source", str(args.source)]
    if args.exercise_restart:
        worker.append("--exercise-restart")
    retries = 0
    exercises = 0
    while True:
        with subprocess.Popen(worker) as process:
            def stop_worker(signum, frame):
                process.send_signal(signum)
                raise SystemExit(128 + signum)

            previous = {sig: signal.signal(sig, stop_worker)
                        for sig in (signal.SIGINT, signal.SIGTERM)}
            try:
                status = process.wait()
            finally:
                for sig, handler in previous.items():
                    signal.signal(sig, handler)
        if status == 0:
            return 0
        if status == EXERCISE and args.exercise_restart and exercises < 2:
            exercises += 1
            continue
        if status not in (RETRY, -signal.SIGKILL, -signal.SIGTERM) or retries == 8:
            return status
        delay = min(2 ** retries, 30)
        print(f"Worker exited {status}. Restarting from Git in {delay}s.", flush=True)
        time.sleep(delay)
        retries += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[1])
    parser.add_argument("--source", type=Path,
                        default=Path("/workspace/theory_of_finite_quantum_mechanics"))
    parser.add_argument("--exercise-restart", action="store_true")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not args.worker:
        return supervisor(args)
    try:
        transfer(args)
    except (RemoteFailure, subprocess.TimeoutExpired) as error:
        print(error, file=sys.stderr, flush=True)
        return RETRY
    except (InvalidMigration, OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
