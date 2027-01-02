"""Replay a selected-path Git-object capsule for the approved live-residual move.

The capsule binds A/B object contents, B's recorded parent A, and the selected
source/manifest paths. It is not a full checkout or current-HEAD ancestry proof.
Squash/rebase history and ordinary later Python edits are permitted.
AuthorityEffect: None; no execution or semantic-equivalence claim.
"""

from __future__ import annotations

import argparse
import base64
import binascii
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

SOURCE_REVISION = "bce7bfbe5cd37dcaf80ce4744ee7a9f7a4f435d4"
SUCCESSOR_REVISION = "bd3fbdb97afa830ad6201129ed0b4c44aacc01f9"
OLD_SOURCE = "omega_engine_woland/domain/research/live_residual.py"
NEW_SOURCE = "omega_engine_woland/use_cases/research/live_residual.py"
# Current-tree locators for the same relocation, after the 2027-01-01 Moscow
# decomposition moved the woland tree. These are NOT part of the historical
# capsule binding above: OLD_SOURCE/NEW_SOURCE name the paths as they were at
# SOURCE_REVISION/SUCCESSOR_REVISION and must never be rewritten to match the
# current tree. Only _require_current_forward_paths resolves through these.
CURRENT_OLD_SOURCE = "omega_engine/moscow/woland/domain/research/live_residual.py"
CURRENT_NEW_SOURCE = "omega_engine/moscow/woland/use_cases/research/live_residual.py"
ORIGINAL_SOURCE = "omega_engine_agentic_research_swarm/domain/live_residual.py"
HISTORICAL_MANIFEST = (
    "omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/woland_consolidation_20260906.json"
)
SCHEMA = "omega.woland.forward_custody.v2"
CAPSULE_SCHEMA = "omega.git.object_capsule.v1"
NONCLAIMS = (
    "Selected Git object/path content and recorded B.parent=A only; not a full checkout.",
    "No current-HEAD ancestry or merge-mode requirement; object content only.",
    "Later Python edits are permitted; current source bytes are not pinned.",
    "No semantic equivalence, live-estate, execution, ACCEPT, or apply authority.",
)
_OLD_HEADER = b"file_location: omega_engine_woland/domain/research"
_NEW_HEADER = b"file_location: omega_engine_woland/use_cases/research"
_REGULAR_MODES = {b"100644", b"100755"}


class ForwardCustodyError(ValueError):
    """The fixed relocation event cannot be independently replayed."""


def _unique_json_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    record = {}
    for key, value in pairs:
        if key in record:
            raise ForwardCustodyError(f"duplicate forward event JSON key: {key}")
        record[key] = value
    return record


def decode_forward_custody_event(text: str) -> object:
    """Decode an event without last-key-wins ambiguity, including nested objects."""
    return json.loads(text, object_pairs_hook=_unique_json_object)


def _hex(value: object, length: int, label: str) -> str:
    if type(value) is not str or re.fullmatch(f"[0-9a-f]{{{length}}}", value) is None:
        raise ForwardCustodyError(f"invalid {label}")
    return value


def _record(value: object, keys: set[str], label: str) -> dict:
    if (
        type(value) is not dict
        or any(type(key) is not str for key in value)
        or set(value) != keys
    ):
        raise ForwardCustodyError(f"invalid {label} fields")
    return dict(value)


def _literal(value: object, expected: str, label: str) -> str:
    if type(value) is not str or value != expected:
        raise ForwardCustodyError(f"invalid {label}")
    return value


def _snapshot(event: object) -> dict:
    event = _record(
        event,
        {
            "schema",
            "authority_effect",
            "historical_manifest",
            "predecessor",
            "successor",
            "mutation_shape",
            "change_scope",
            "nonclaims",
            "git_object_capsule",
        },
        "forward event",
    )
    for key, expected in (
        ("schema", SCHEMA),
        ("authority_effect", "None"),
        ("mutation_shape", "CONTENT_CHANGED"),
        ("change_scope", "module_location_header_only"),
    ):
        event[key] = _literal(event[key], expected, key)
    manifest = _record(
        event["historical_manifest"], {"path", "git_blob", "sha256"}, "manifest"
    )
    manifest["path"] = _literal(manifest["path"], HISTORICAL_MANIFEST, "manifest path")
    manifest["git_blob"] = _hex(manifest["git_blob"], 40, "manifest Git blob")
    manifest["sha256"] = _hex(manifest["sha256"], 64, "manifest SHA256")
    event["historical_manifest"] = manifest
    for key, path in (("predecessor", OLD_SOURCE), ("successor", NEW_SOURCE)):
        row = _record(event[key], {"revision", "path", "git_blob", "sha256"}, key)
        row["path"] = _literal(row["path"], path, f"{key} path")
        row["revision"] = _hex(row["revision"], 40, f"{key} revision")
        row["git_blob"] = _hex(row["git_blob"], 40, f"{key} Git blob")
        row["sha256"] = _hex(row["sha256"], 64, f"{key} SHA256")
        event[key] = row
    _literal(event["predecessor"]["revision"], SOURCE_REVISION, "approved predecessor")
    _literal(event["successor"]["revision"], SUCCESSOR_REVISION, "approved successor")
    nonclaims = event["nonclaims"]
    if (
        type(nonclaims) is not list
        or any(type(value) is not str for value in nonclaims)
        or tuple(nonclaims) != NONCLAIMS
    ):
        raise ForwardCustodyError("invalid nonclaims")
    event["nonclaims"] = list(nonclaims)
    capsule = _record(event["git_object_capsule"], {"schema", "objects"}, "capsule")
    capsule["schema"] = _literal(capsule["schema"], CAPSULE_SCHEMA, "capsule schema")
    if type(capsule["objects"]) is not list or not capsule["objects"]:
        raise ForwardCustodyError("invalid capsule objects")
    records = []
    for value in capsule["objects"]:
        row = _record(value, {"git_object", "kind", "base64"}, "capsule object")
        row["git_object"] = _hex(row["git_object"], 40, "capsule Git object")
        if type(row["kind"]) is not str or row["kind"] not in {
            "commit",
            "tree",
            "blob",
        }:
            raise ForwardCustodyError("invalid capsule object kind")
        if type(row["base64"]) is not str:
            raise ForwardCustodyError("invalid capsule object base64")
        records.append(row)
    capsule["objects"] = records
    event["git_object_capsule"] = capsule
    return event


def _object_id(kind: str, payload: bytes) -> str:
    """Git SHA-1 object identity, not a new authorization or signature scheme."""
    header = f"{kind} {len(payload)}\0".encode("ascii")
    return hashlib.sha1(header + payload, usedforsecurity=False).hexdigest()


def _decoded_objects(event: dict) -> dict[str, tuple[str, bytes]]:
    objects = {}
    for row in event["git_object_capsule"]["objects"]:
        oid = row["git_object"]
        if oid in objects:
            raise ForwardCustodyError("duplicate capsule Git object")
        try:
            payload = base64.b64decode(row["base64"], validate=True)
        except (binascii.Error, ValueError) as exc:
            raise ForwardCustodyError("invalid capsule base64 encoding") from exc
        if base64.b64encode(payload).decode("ascii") != row["base64"]:
            raise ForwardCustodyError("noncanonical capsule base64 encoding")
        if _object_id(row["kind"], payload) != oid:
            raise ForwardCustodyError("capsule Git object hash mismatch")
        objects[oid] = row["kind"], payload
    return objects


def _object(
    objects: dict[str, tuple[str, bytes]], oid: str, kind: str, used: set[str]
) -> bytes:
    if oid not in objects:
        raise ForwardCustodyError(f"missing capsule {kind} object")
    actual_kind, payload = objects[oid]
    if actual_kind != kind:
        raise ForwardCustodyError(f"wrong capsule object kind: expected {kind}")
    used.add(oid)
    return payload


def _commit(payload: bytes) -> tuple[str, tuple[str, ...]]:
    headers, separator, _ = payload.partition(b"\n\n")
    if not separator:
        raise ForwardCustodyError("invalid capsule commit headers")
    trees, parents = [], []
    for line in headers.split(b"\n"):
        if line.startswith((b"tree ", b"parent ")):
            name, value = line.split(b" ", 1)
            try:
                oid = _hex(value.decode("ascii"), 40, "commit header object")
            except UnicodeDecodeError as exc:
                raise ForwardCustodyError("invalid commit header object") from exc
            (trees if name == b"tree" else parents).append(oid)
    if len(trees) != 1:
        raise ForwardCustodyError("ambiguous capsule commit tree")
    return trees[0], tuple(parents)


def _tree(payload: bytes) -> dict[bytes, tuple[bytes, str]]:
    """Parse full raw tree records; path selection does not use substrings."""
    entries = {}
    offset = 0
    while offset < len(payload):
        space = payload.find(b" ", offset)
        nul = payload.find(b"\0", space + 1)
        if space <= offset or nul < 0 or len(payload) - nul - 1 < 20:
            raise ForwardCustodyError("invalid capsule tree record")
        mode, name = payload[offset:space], payload[space + 1 : nul]
        if (
            not mode
            or any(byte not in b"01234567" for byte in mode)
            or not name
            or b"/" in name
            or name in {b".", b".."}
            or name in entries
        ):
            raise ForwardCustodyError("invalid or ambiguous capsule tree entry")
        entries[name] = mode, payload[nul + 1 : nul + 21].hex()
        offset = nul + 21
    return entries


def _resolve(
    objects: dict[str, tuple[str, bytes]], tree: str, path: str, used: set[str]
) -> tuple[bytes, str] | None:
    parts = path.encode("utf-8").split(b"/")
    for index, part in enumerate(parts):
        entries = _tree(_object(objects, tree, "tree", used))
        entry = entries.get(part)
        if entry is None:
            return None
        mode, oid = entry
        if index == len(parts) - 1:
            return mode, oid
        if mode != b"40000":
            raise ForwardCustodyError(f"non-directory capsule path component: {path}")
        tree = oid
    raise ForwardCustodyError("empty capsule path")


def _required_file(entry: tuple[bytes, str] | None, path: str) -> tuple[bytes, str]:
    if entry is None:
        raise ForwardCustodyError(f"missing committed file: {path}")
    if entry[0] not in _REGULAR_MODES:
        raise ForwardCustodyError(f"not a regular Git file: {path}")
    return entry


def _historical_binding(payload: bytes) -> None:
    try:
        manifest = json.loads(payload)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ForwardCustodyError("unreadable historical manifest") from exc
    if type(manifest) is not dict or type(manifest.get("entries")) is not list:
        raise ForwardCustodyError("invalid historical entries")
    entries = manifest["entries"]
    if any(type(row) is not dict for row in entries):
        raise ForwardCustodyError("invalid historical entry")
    predecessors = [row for row in entries if row.get("destination") == OLD_SOURCE]
    if (
        len(predecessors) != 1
        or predecessors[0].get("source") != ORIGINAL_SOURCE
        or predecessors[0].get("disposition") != "relocated"
    ):
        raise ForwardCustodyError("unaccounted historical predecessor")
    if any(row.get("destination") == NEW_SOURCE for row in entries):
        raise ForwardCustodyError("forward target collides with historical destination")


def _require_current_containment(root: Path, path: Path, label: str) -> None:
    try:
        contained = path.resolve().is_relative_to(root.resolve())
    except (OSError, RuntimeError) as exc:
        raise ForwardCustodyError(f"cannot resolve current {label}") from exc
    if not contained:
        raise ForwardCustodyError(f"current {label} escapes repository root")


def _require_relocation_parents(objects: dict, used: set[str]) -> tuple[str, str]:
    a_tree, _ = _commit(_object(objects, SOURCE_REVISION, "commit", used))
    b_tree, b_parents = _commit(_object(objects, SUCCESSOR_REVISION, "commit", used))
    if b_parents != (SOURCE_REVISION,):
        raise ForwardCustodyError("recorded B.parent must be exactly A")
    return a_tree, b_tree


def _require_relocation_bytes(objects: dict, event: dict, a_tree: str, b_tree: str, used: set[str]) -> None:
    before = _required_file(_resolve(objects, a_tree, OLD_SOURCE, used), OLD_SOURCE)
    after = _required_file(_resolve(objects, b_tree, NEW_SOURCE, used), NEW_SOURCE)
    if _resolve(objects, a_tree, NEW_SOURCE, used) is not None:
        raise ForwardCustodyError("forward target already existed at A")
    if _resolve(objects, b_tree, OLD_SOURCE, used) is not None:
        raise ForwardCustodyError("predecessor remains in relocation commit")
    if before[0] != after[0]:
        raise ForwardCustodyError("relocation changed regular file mode")
    before_bytes = _object(objects, before[1], "blob", used)
    after_bytes = _object(objects, after[1], "blob", used)
    for key, oid, payload in (
        ("predecessor", before[1], before_bytes),
        ("successor", after[1], after_bytes),
    ):
        if (
            event[key]["git_blob"] != oid
            or event[key]["sha256"] != hashlib.sha256(payload).hexdigest()
        ):
            raise ForwardCustodyError(
                "forward event differs from capsule source objects"
            )
    if before_bytes.count(_OLD_HEADER) != 1 or after_bytes != before_bytes.replace(
        _OLD_HEADER, _NEW_HEADER, 1
    ):
        raise ForwardCustodyError(
            "relocation changed more than the module location header"
        )


def _require_historical_manifest(
    root: Path, objects: dict, event: dict, a_tree: str, b_tree: str, used: set[str]
) -> None:
    a_manifest = _required_file(
        _resolve(objects, a_tree, HISTORICAL_MANIFEST, used), HISTORICAL_MANIFEST
    )
    b_manifest = _required_file(
        _resolve(objects, b_tree, HISTORICAL_MANIFEST, used), HISTORICAL_MANIFEST
    )
    if a_manifest != b_manifest:
        raise ForwardCustodyError("historical manifest changed in relocation commit")
    manifest_path = root / HISTORICAL_MANIFEST
    if not manifest_path.is_file() or manifest_path.is_symlink():
        raise ForwardCustodyError("missing regular historical manifest on disk")
    _require_current_containment(root, manifest_path, "historical manifest")
    historical = manifest_path.read_bytes()
    if (
        _object_id("blob", historical) != a_manifest[1]
        or event["historical_manifest"]["git_blob"] != a_manifest[1]
        or event["historical_manifest"]["sha256"]
        != hashlib.sha256(historical).hexdigest()
    ):
        raise ForwardCustodyError(
            "current historical manifest differs from capsule binding"
        )
    _historical_binding(historical)


def _require_current_forward_paths(root: Path) -> None:
    old_path, new_path = root / CURRENT_OLD_SOURCE, root / CURRENT_NEW_SOURCE
    if old_path.exists() or old_path.is_symlink():
        raise ForwardCustodyError("forward predecessor restored on disk")
    if not new_path.is_file() or new_path.is_symlink():
        raise ForwardCustodyError("missing regular forward target on disk")
    _require_current_containment(root, new_path, "forward target")


def _replay_capsule(root: Path, event: dict) -> None:
    """Verify object content and current loci without accessing any Git repository."""
    objects = _decoded_objects(event)
    used: set[str] = set()
    a_tree, b_tree = _require_relocation_parents(objects, used)
    _require_relocation_bytes(objects, event, a_tree, b_tree, used)
    _require_historical_manifest(root, objects, event, a_tree, b_tree, used)
    if set(objects) != used:
        raise ForwardCustodyError("unused capsule Git objects")
    _require_current_forward_paths(root)


def validate_forward_custody(root: Path, event: object) -> dict:
    """Replay selected object/path custody; current Git history is not consulted."""
    snapshot = _snapshot(event)
    _replay_capsule(root, snapshot)
    return snapshot


def _git_environment() -> dict[str, str]:
    """Exclude hook-inherited repository selection before generator queries."""
    environment = dict(os.environ)
    try:
        result = subprocess.run(
            ["git", "rev-parse", "--local-env-vars"],
            env=environment,
            check=True,
            capture_output=True,
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise ForwardCustodyError("cannot isolate Git environment") from exc
    for name in result.stdout.decode("ascii").splitlines():
        environment.pop(name, None)
    environment["GIT_NO_REPLACE_OBJECTS"] = "1"
    return environment


def _git(root: Path, environment: dict[str, str], *args: str) -> bytes:
    try:
        return subprocess.run(
            ["git", "-C", str(root), *args],
            env=environment,
            check=True,
            capture_output=True,
            timeout=30,
        ).stdout
    except (OSError, subprocess.SubprocessError) as exc:
        raise ForwardCustodyError(f"Git custody query failed: {args[0]}") from exc


def _capture_object(
    root: Path,
    environment: dict[str, str],
    objects: dict[str, tuple[str, bytes]],
    oid: str,
    kind: str,
) -> bytes:
    if oid in objects:
        actual_kind, payload = objects[oid]
        if actual_kind != kind:
            raise ForwardCustodyError("inconsistent measured Git object kind")
        return payload
    payload = _git(root, environment, "cat-file", kind, oid)
    if _object_id(kind, payload) != oid:
        raise ForwardCustodyError("measured Git object hash mismatch")
    objects[oid] = kind, payload
    return payload


def _capture_path(
    root: Path,
    environment: dict[str, str],
    objects: dict[str, tuple[str, bytes]],
    tree: str,
    path: str,
) -> tuple[bytes, str] | None:
    """Use Git's path lookup for generation, independent of the binary replay parser."""
    parts = path.split("/")
    for index, part in enumerate(parts):
        _capture_object(root, environment, objects, tree, "tree")
        raw = _git(root, environment, "ls-tree", "-z", tree, "--", part)
        if raw == b"":
            return None
        records = raw.split(b"\0")
        if len(records) != 2 or records[-1] != b"":
            raise ForwardCustodyError(f"ambiguous measured Git path: {path}")
        metadata, separator, name = records[0].partition(b"\t")
        fields = metadata.split()
        if not separator or len(fields) != 3 or name != part.encode("utf-8"):
            raise ForwardCustodyError(f"invalid measured Git path: {path}")
        mode = fields[0].lstrip(b"0")
        oid = _hex(fields[2].decode("ascii"), 40, "measured Git path object")
        if index == len(parts) - 1:
            if fields[1] != b"blob" or mode not in _REGULAR_MODES:
                raise ForwardCustodyError(f"not a regular Git file: {path}")
            return mode, oid
        if fields[1] != b"tree" or mode != b"40000":
            raise ForwardCustodyError(f"non-directory measured Git path: {path}")
        tree = oid
    raise ForwardCustodyError("empty measured Git path")


def measure_forward_custody(root: Path, successor_revision: str) -> dict:
    """Measure the fixed A/B selected-path capsule through read-only Git queries."""
    successor_revision = _hex(successor_revision, 40, "successor revision")
    _literal(successor_revision, SUCCESSOR_REVISION, "approved successor")
    environment = _git_environment()
    objects: dict[str, tuple[str, bytes]] = {}
    a_tree, _ = _commit(
        _capture_object(root, environment, objects, SOURCE_REVISION, "commit")
    )
    b_tree, _ = _commit(
        _capture_object(root, environment, objects, successor_revision, "commit")
    )
    before = _required_file(
        _capture_path(root, environment, objects, a_tree, OLD_SOURCE), OLD_SOURCE
    )
    after = _required_file(
        _capture_path(root, environment, objects, b_tree, NEW_SOURCE), NEW_SOURCE
    )
    _capture_path(root, environment, objects, a_tree, NEW_SOURCE)
    _capture_path(root, environment, objects, b_tree, OLD_SOURCE)
    a_manifest = _required_file(
        _capture_path(root, environment, objects, a_tree, HISTORICAL_MANIFEST),
        HISTORICAL_MANIFEST,
    )
    _capture_path(root, environment, objects, b_tree, HISTORICAL_MANIFEST)
    before_bytes = _capture_object(root, environment, objects, before[1], "blob")
    after_bytes = _capture_object(root, environment, objects, after[1], "blob")
    # The shipped historical file supplies these bytes during offline replay;
    # do not duplicate its blob in the selected-object capsule.
    historical = _git(root, environment, "cat-file", "blob", a_manifest[1])
    event = {
        "schema": SCHEMA,
        "authority_effect": "None",
        "historical_manifest": {
            "path": HISTORICAL_MANIFEST,
            "git_blob": a_manifest[1],
            "sha256": hashlib.sha256(historical).hexdigest(),
        },
        "predecessor": {
            "revision": SOURCE_REVISION,
            "path": OLD_SOURCE,
            "git_blob": before[1],
            "sha256": hashlib.sha256(before_bytes).hexdigest(),
        },
        "successor": {
            "revision": successor_revision,
            "path": NEW_SOURCE,
            "git_blob": after[1],
            "sha256": hashlib.sha256(after_bytes).hexdigest(),
        },
        "mutation_shape": "CONTENT_CHANGED",
        "change_scope": "module_location_header_only",
        "nonclaims": list(NONCLAIMS),
        "git_object_capsule": {
            "schema": CAPSULE_SCHEMA,
            "objects": [
                {
                    "git_object": oid,
                    "kind": kind,
                    "base64": base64.b64encode(payload).decode("ascii"),
                }
                for oid, (kind, payload) in sorted(objects.items())
            ],
        },
    }
    return validate_forward_custody(root, event)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root", type=Path, default=Path(__file__).resolve().parents[3]
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--successor", help="Measure the approved full successor commit SHA"
    )
    mode.add_argument(
        "--check", type=Path, help="Replay a saved capsule; no Git access"
    )
    args = parser.parse_args()
    try:
        if args.check is not None:
            event = decode_forward_custody_event(args.check.read_text(encoding="utf-8"))
            result = validate_forward_custody(args.root, event)
        else:
            result = measure_forward_custody(args.root, args.successor)
    except (OSError, ValueError, RecursionError) as exc:
        print(
            json.dumps(
                {
                    "status": "REFUSED",
                    "error": {"code": "FORWARD_CUSTODY_REFUSED", "message": str(exc)},
                    "authority_effect": "None",
                }
            )
        )
        return 1
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
