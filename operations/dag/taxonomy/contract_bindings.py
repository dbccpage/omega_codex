"""Resolve exact source-to-governance bindings inside one Git tree.

The tree supplies regular tracked paths and Git blob OIDs in `paths`,
`read(path)` for raw bytes, and `sha256(path)` for their hex digest.
`current_path` follows a source placement when every documented route stays in
its language and reaches the same tracked file. `matches_edition(old, current)`
also checks every available custody digest and Git blob OID along those routes.
`lookup` takes a tracked Lean or Rust source and returns three fields:

* status: current, relocated, missing, ambiguous, invalid, stale, source_missing
* records: sorted paths of candidate envelopes, including conflicting records
* bound_path: artifact spelling from a verified current or relocated binding

A relocated envelope binds an earlier name for the exact source bytes. Neither
positive status evaluates a score, verifies a proof, or grants an L4D rating.
"""

from __future__ import annotations

import csv
import io
import sys
from collections import defaultdict
from graphlib import CycleError, TopologicalSorter
from pathlib import Path


# The governance auditor is also an executable package and uses audit_lib imports.
AUDIT_ROOT = str(Path(__file__).resolve().parents[3] / "governance/e2e_yaml_audit")
if AUDIT_ROOT not in sys.path:
    sys.path.insert(0, AUDIT_ROOT)

from audit_lib.governance_validators import (
    SHA256_RE,
    canonical_lean_record_path,
    canonical_rust_record_path,
    legacy_sibling_companion_path,
    validate_companion_document,
)
from audit_lib.yaml_fastload import load_strict_json_object_bytes


LEAN_CUSTODY = "fm/lean/SourceTaxonomy.tsv"
LEAN_RECEIPTS = "dag/derivations/lean_receipt_relocations.json"
MUB_SOURCES = "fm/lean/MUB/source_map.tsv"
RUST_DIRECTORIES = "code/rust/math/directory_moves.tsv"
RUST_LEDGER_FIELDS = {
    "code/rust/physics_inventory/relocation_map.jsonl": ("from", "to"),
    "code/rust/physics_inventory/flattening_map.jsonl": ("source", "target"),
}


def _tsv(raw):
    return csv.DictReader(io.StringIO(raw.decode("utf-8"), newline=""), delimiter="\t")


def _answer(status, records=(), bound_path=None):
    return {"status": status, "records": sorted(records), "bound_path": bound_path}


def _artifact(record):
    # Mirrors governance/descriptor.rs::binding, including its older contract layout.
    if not isinstance(record, dict):
        raise ValueError("artifact record must be an object")
    art = record.get("artifact")
    if art is None:
        path, digest, language = record.get("subject"), record.get("source_sha256"), None
    elif isinstance(art, dict):
        path, digest, language = art.get("path"), art.get("sha256"), art.get("language")
        if language is not None and not isinstance(language, str):
            raise ValueError("artifact.language is malformed")
    else:
        raise ValueError("artifact must be an object")
    if not isinstance(path, str) or not path or not isinstance(digest, str) or not SHA256_RE.fullmatch(digest):
        raise ValueError("invalid artifact path or SHA-256")
    return path, digest, language


class ContractBindings:
    def __init__(self, tree):
        self.tree = tree
        self.forward = defaultdict(set)
        self.reverse = defaultdict(set)
        self.directories = defaultdict(set)
        self.previous_directories = defaultdict(set)
        self.source_digests = defaultdict(set)
        self.target_editions = defaultdict(set)
        self._read_relocations()

    def _move(self, old, new, source_sha=None):
        if old == new:
            return
        self.forward[old].add(new)
        self.reverse[new].add(old)
        if source_sha is not None:
            self.source_digests[old].add(source_sha)

    def _read_relocations(self):
        exists = self.tree.paths.__contains__
        for ledger, (before, after) in RUST_LEDGER_FIELDS.items():
            if exists(ledger):
                for line in self.tree.read(ledger).splitlines():
                    row = load_strict_json_object_bytes(line, source_name=ledger)
                    self._move(row[before], row[after], row["before_sha256"])
                    if row[before] != row[after]:
                        self.target_editions[(row[before], row[after])].add((None, row["after_sha256"]))
        if exists(RUST_DIRECTORIES):
            for row in _tsv(self.tree.read(RUST_DIRECTORIES)):
                old, new = row["previous_directory"], row["current_directory"]
                if new == old or new.startswith(old + "/") or old.startswith(new + "/"):
                    raise ValueError(f"overlapping directory relocation {old!r} to {new!r}")
                self.directories[old].add(new)
                self.previous_directories[new].add(old)
        if exists(LEAN_RECEIPTS):
            for old, new in load_strict_json_object_bytes(self.tree.read(LEAN_RECEIPTS), source_name=LEAN_RECEIPTS).items():
                self._move(old, new)
        if exists(MUB_SOURCES):
            for row in _tsv(self.tree.read(MUB_SOURCES)):
                old, new = row["original_path"], row["current_path"]
                self._move(old, new)
                if old != new:
                    # This inventory hashes current_path, including edited editions.
                    self.target_editions[(old, new)].add((None, row["sha256"]))
        if exists(LEAN_CUSTODY):
            for row in _tsv(self.tree.read(LEAN_CUSTODY)):
                if row["placement"] != "placed":
                    continue
                old, new = row["source"], row["current_home"]
                self._move(old, new, row["source_sha256"])
                self.target_editions[(old, new)].add((row["source_blob"], None))
                self.target_editions[(old, new)].add((row["current_blob"], None))

    @staticmethod
    def _neighbors(path, exact, directories):
        neighbors = set(exact.get(path, ()))
        if not neighbors and path.startswith("code/rust/"):
            # A file-specific move takes precedence over a directory-only move.
            parts = path.split("/")
            for end in range(len(parts) - 1, 1, -1):
                directory = "/".join(parts[:end])
                if directory in directories:
                    suffix = "/".join(parts[end:])
                    return {new + "/" + suffix for new in directories[directory]}, directory
        return neighbors, None

    def _targets(self, old):
        """Return tracked destinations and whether every permitted route reaches one."""
        if old in self.tree.paths:
            return {old}, True
        pending = [(old, frozenset())]
        branches, targets = {}, set()
        complete = True
        while pending:
            step = pending.pop()
            path, directories_used = step
            if path in self.tree.paths:
                targets.add(path)
                continue
            if step in branches:
                continue
            neighbors, directory = self._neighbors(path, self.forward, self.directories)
            # Like the DAG path repair, detect a repeating directory rule even
            # when a cyclic rewrite keeps growing the path. An explicit file row
            # is a new anchor for any subsequent directory-only chain.
            if directory in directories_used:
                branches[step] = set()
                complete = False
                continue
            next_directories = directories_used | {directory} if directory else frozenset()
            suffix = ".rs" if path.endswith(".rs") else ".lean" if path.endswith(".lean") else ""
            branches[step] = {(target, next_directories) for target in neighbors if target.endswith(suffix)}
            if not neighbors or len(branches[step]) != len(neighbors):
                complete = False
            pending.extend(branches[step])
        # Visiting a path twice may be either a cycle or a valid convergent
        # diamond. A cyclic branch stays unresolved even when it also has an exit.
        try:
            TopologicalSorter(branches).prepare()
        except CycleError:
            complete = False
        return targets, complete

    def current_path(self, recorded_path):
        """Preserve extant locators; follow only explicit, uniquely placed custody."""
        if recorded_path in self.tree.paths:
            return recorded_path
        targets, complete = self._targets(recorded_path)
        return next(iter(targets)) if complete and len(targets) == 1 else recorded_path

    def _record_candidates(self, current):
        pending = [(current, frozenset())]
        visited = set()
        candidates = defaultdict(set)
        exists = self.tree.paths.__contains__
        while pending:
            step = pending.pop()
            path, directories_used = step
            if step in visited or (path != current and exists(path)) or not path.endswith(
                ".rs" if current.endswith(".rs") else ".lean"
            ):
                continue
            visited.add(step)
            canonical = canonical_rust_record_path(path) or canonical_lean_record_path(path, exists)
            sibling = legacy_sibling_companion_path(path, exists)
            locations = {canonical, sibling}
            if path != current:
                # Once a source and its colliding sibling have moved, the tree
                # cannot reconstruct which policy spelling was used originally.
                # The full filename and stem are both checked against the artifact.
                locations.add(path + ".contract.score.yaml")
                locations.add(path.rsplit(".", 1)[0] + ".contract.score.yaml")
                if path.startswith("lean4/"):
                    for collision in (True, False):
                        locations.add(canonical_lean_record_path(path, lambda _: collision))
            for record in locations:
                if record and exists(record):
                    candidates[record].add(path)
            # Reverse discovery includes both forms. The forward resolution below
            # rules out a directory predecessor whose exact row takes it elsewhere.
            pending.extend((old, frozenset()) for old in self.reverse.get(path, ()))
            if path.startswith("code/rust/"):
                previous, directory = self._neighbors(path, {}, self.previous_directories)
                if directory and directory not in directories_used:
                    pending.extend((old, directories_used | {directory}) for old in previous)
        return candidates

    def _record_status(self, record, path, digest):
        try:
            doc = load_strict_json_object_bytes(self.tree.read(record), source_name=record)
            if validate_companion_document(doc, record):
                return "invalid"
            if not isinstance(doc["artifact"], str):
                return "invalid"
            for history in ("contract_history", "scoring_history"):
                # The shared validator checks the tail, digest, size and typed
                # payload equality. Enforce duplicate-key rejection in active raw JSON.
                entry = doc[history][-1]
                payload = load_strict_json_object_bytes(entry["raw_utf8"].encode(), source_name=record)
                if history == "scoring_history" and (
                    payload.get("schema_version") != "2.0.0" or type(payload.get("is_complete")) is not bool
                ):
                    return "invalid"
                art_path, art_sha, language = _artifact(payload)
                if (history == "scoring_history" or language is not None) and language != (
                    "Rust" if path.endswith(".rs") else "Lean 4"
                ):
                    return "invalid"
                if doc["artifact"] != path or art_path != path or art_sha != digest:
                    return "stale"
        except (ValueError, RecursionError):
            return "invalid"
        return "current"

    def matches_edition(self, origin, current):
        """Whether this placed route and every available custody pin agree with the tracked edition.

        An unchanged locator needs no relocation pins. For a moved locator, a
        caller asserting historical byte equality must also check an independent
        digest such as the DAG source SHA-256 or the active governance record.
        """
        if current not in self.tree.paths or self.current_path(origin) != current:
            return False
        if origin == current:
            return True
        digest = self.tree.sha256(current)
        pending, visited = [origin], set()
        blob = self.tree.paths[current]
        while pending:
            path = pending.pop()
            if path in visited or path == current:
                continue
            visited.add(path)
            if self.source_digests.get(path, {digest}) != {digest}:
                return False
            neighbors, _ = self._neighbors(path, self.forward, self.directories)
            for target in neighbors:
                for expected_blob, sha in self.target_editions.get((path, target), ()):
                    if (expected_blob is not None and expected_blob != blob) or (sha is not None and sha != digest):
                        return False
                pending.append(target)
        return True

    def lookup(self, path):
        """Check the envelope, active contract and active score against tracked bytes."""
        if path not in self.tree.paths:
            return _answer("source_missing")
        if not path.endswith((".lean", ".rs")):
            return _answer("missing")
        available = {}
        ambiguous = False
        for record, origins in self._record_candidates(path).items():
            for origin in origins:
                targets, complete = self._targets(origin)
                if path in targets:
                    ambiguous |= not complete or len(targets) != 1 or record in available
                    available[record] = origin
        if not available:
            return _answer("missing")
        if ambiguous or len(available) > 1:
            return _answer("ambiguous", available)
        record, origin = next(iter(available.items()))
        digest = self.tree.sha256(path)
        status = self._record_status(record, origin, digest)
        if status != "current":
            return _answer(status, available)
        if origin != path:
            if not self.matches_edition(origin, path):
                return _answer("stale", available)
            status = "relocated"
        return _answer(status, available, origin)
