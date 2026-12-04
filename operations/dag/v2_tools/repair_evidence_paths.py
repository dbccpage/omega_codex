"""Reconcile active evidence locators through the recorded Rust moves.

Original receipts and migration manifests remain the historical record.
The generated repair record distinguishes byte equality from changed sources.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
from collections import Counter
from contextlib import contextmanager
from functools import cache
from pathlib import Path

try:
    from operations.dag.v2_tools.migrate_v1_to_v2 import resolve_rust_crate_target
except ImportError:
    from migrate_v1_to_v2 import resolve_rust_crate_target

ROOT = Path(__file__).resolve().parents[3]
RECORD = "dag/v2/receipts/evidence_path_repair.json"
SOURCE_UPDATES = "dag/v2/receipts/raw_source_binding_updates.json"
JOURNAL_DIRECTORY = ".dag-repair-local/evidence-path-repair"
JOURNAL_SCHEMA = "omega_codex.evidence_path_repair_pending/1"
MAX_FILE_BYTES = 32 * 1024 * 1024
MAX_PLAN_BYTES = 128 * 1024 * 1024
MAX_JOURNAL_BYTES = 16 * 1024 * 1024
MAX_STAGE_BYTES = 2 * MAX_PLAN_BYTES + 2 * MAX_FILE_BYTES + MAX_JOURNAL_BYTES
MAX_WRITES = 10_000
MAX_INPUTS = 50_000


@cache
def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path: Path, value, *, sorted_keys: bool = True) -> None:
    path.write_text(
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=sorted_keys) + "\n",
        encoding="utf-8",
        newline="\n",
    )


def _encoded(value, *, sorted_keys: bool = True) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=sorted_keys) + "\n").encode("utf-8")


def _sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _inside(root: Path, relative: str) -> Path:
    if not isinstance(relative, str) or not relative or "\\" in relative or ":" in relative:
        raise ValueError(f"Invalid repair path: {relative!r}")
    if any(part in {"", ".", ".."} for part in relative.split("/")):
        raise ValueError(f"Invalid repair path: {relative!r}")
    path = (root / relative).resolve()
    if not path.is_relative_to(root) or path == root:
        raise ValueError(f"Repair path outside repository: {relative!r}")
    return path


def _physical_digest(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def _head(root: Path) -> str:
    return subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()


def _target(root: Path, relative: str) -> Path:
    allowed = relative in {"dag/derivation_dag.json", "dag/build_dag_inputs.json", "dag/v2/manifest.json", RECORD}
    if not allowed and not (relative.startswith("dag/v2/nodes/") and relative.endswith(".json")):
        raise ValueError(f"Not a repair output: {relative}")
    return _inside(root, relative)


@contextmanager
def _repair_lock(staging: Path):
    """An OS lock is released even if a process exits before Python cleanup."""
    staging.mkdir(parents=True, exist_ok=True)
    lock_path = staging / "apply.lock"
    if lock_path.is_symlink():
        raise ValueError("Repair lock must not be a symbolic link")
    with lock_path.open("a+b") as lock:
        if lock.seek(0, os.SEEK_END) == 0:
            lock.write(b"\0")
            lock.flush()
        lock.seek(0)
        if os.name == "nt":
            import msvcrt

            try:
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            except OSError as exc:
                raise ValueError("Another evidence repair is running") from exc
        else:
            import fcntl

            try:
                fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as exc:
                raise ValueError("Another evidence repair is running") from exc
        try:
            yield
        finally:
            lock.seek(0)
            if os.name == "nt":
                msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(lock.fileno(), fcntl.LOCK_UN)


def _durable_write(path: Path, raw: bytes) -> None:
    with path.open("wb") as output:
        output.write(raw)
        output.flush()
        os.fsync(output.fileno())


def _install_payload(target: Path, raw: bytes, staging: Path) -> None:
    # Keep the sealed payload intact; this single scratch slot cannot accumulate.
    replacement = staging / "replacement.bin"
    _durable_write(replacement, raw)
    os.replace(replacement, target)


def _journal_digest(journal: dict) -> str:
    return _sha(_encoded({key: value for key, value in journal.items() if key != "plan_sha256"}))


def _validate_live_inputs(root: Path, journal: dict) -> None:
    if _head(root) != journal["source_revision"]:
        raise ValueError("Prepared repair Git revision changed; retained journal needs review")
    writes = {row["path"]: row for row in journal["writes"]}
    for relative, expected in journal["input_sha256"].items():
        path = _inside(root, relative)
        if not path.is_file():
            raise ValueError(f"Prepared repair input disappeared: {relative}")
        allowed = {expected}
        if relative in writes:
            allowed.add(writes[relative]["after_sha256"])
        if _physical_digest(path) not in allowed:
            raise ValueError(f"Prepared repair input changed: {relative}")
    for row in journal["writes"]:
        path = _target(root, row["path"])
        actual = _physical_digest(path) if path.is_file() else None
        if actual not in {row["before_sha256"], row["after_sha256"]}:
            raise ValueError(f"Prepared repair output has unrelated bytes: {row['path']}")


def _stage_plan(root: Path, staging: Path, journal: dict, payloads: list[tuple[bytes | None, bytes]]) -> None:
    existing = {}
    for path in staging.iterdir():
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Unexpected repair staging entry: {path.name}")
        existing[path.name] = path.stat().st_size
    prospective = dict(existing)
    for index, (before, after) in enumerate(payloads):
        if before is not None:
            prospective[f"{index:06d}.before"] = len(before)
        prospective[f"{index:06d}.after"] = len(after)
    encoded = _encoded(journal)
    if len(encoded) > MAX_JOURNAL_BYTES or sum(prospective.values()) + len(encoded) + MAX_FILE_BYTES > MAX_STAGE_BYTES:
        raise ValueError("Repair staging exceeds its declared size limit")
    for index, (before, after) in enumerate(payloads):
        if before is not None:
            _durable_write(staging / f"{index:06d}.before", before)
        _durable_write(staging / f"{index:06d}.after", after)
    _validate_live_inputs(root, journal)
    pending = staging / "journal.pending"
    _durable_write(pending, encoded)
    os.replace(pending, staging / "journal.json")


def _load_prepared_plan(root: Path, staging: Path) -> dict:
    path = staging / "journal.json"
    if path.is_symlink() or path.stat().st_size > MAX_JOURNAL_BYTES:
        raise ValueError("Repair journal exceeds its declared size limit")
    journal = load(path)
    if (journal.get("schema_version") != JOURNAL_SCHEMA or journal.get("repository_root") != root.as_posix()
            or journal.get("plan_sha256") != _journal_digest(journal)):
        raise ValueError("Invalid repair recovery journal")
    if not isinstance(journal.get("writes"), list) or not 1 <= len(journal["writes"]) <= MAX_WRITES:
        raise ValueError("Invalid repair journal output count")
    if not isinstance(journal.get("input_sha256"), dict) or len(journal["input_sha256"]) > MAX_INPUTS:
        raise ValueError("Invalid repair journal input count")
    seen, payload_bytes = set(), 0
    for index, row in enumerate(journal["writes"]):
        _target(root, row["path"])
        if row["path"] in seen:
            raise ValueError("Duplicate recovery output")
        seen.add(row["path"])
        for suffix, expected in [("before", row["before_sha256"]), ("after", row["after_sha256"])]:
            if expected is None and suffix == "before":
                continue
            payload = staging / f"{index:06d}.{suffix}"
            if not isinstance(expected, str) or not re.fullmatch("[0-9a-f]{64}", expected):
                raise ValueError("Invalid recovery payload digest")
            if payload.is_symlink() or payload.stat().st_size > MAX_FILE_BYTES or _physical_digest(payload) != expected:
                raise ValueError(f"Repair recovery payload differs: {payload.name}")
            payload_bytes += payload.stat().st_size
    if payload_bytes > MAX_PLAN_BYTES or journal["writes"][-1]["path"] != RECORD:
        raise ValueError("Invalid repair recovery payload scope")
    return journal


def _require_applied_outputs(root: Path, journal: dict, *, include_record: bool) -> None:
    for row in journal["writes"]:
        if row["path"] == RECORD and not include_record:
            continue
        path = _target(root, row["path"])
        if not path.is_file() or _physical_digest(path) != row["after_sha256"]:
            raise ValueError(f"Prepared repair output is not fully applied: {row['path']}")


def _apply_prepared_plan(root: Path, staging: Path, journal: dict) -> dict:
    _validate_live_inputs(root, journal)
    for index, row in enumerate(journal["writes"]):
        # The ledger is published only after every other output and input agree.
        if row["path"] == RECORD:
            _validate_live_inputs(root, journal)
            _require_applied_outputs(root, journal, include_record=False)
        target = _target(root, row["path"])
        actual = _physical_digest(target) if target.is_file() else None
        if actual == row["after_sha256"]:
            continue
        if actual != row["before_sha256"]:
            raise ValueError(f"Repair target changed during application: {row['path']}")
        _install_payload(target, (staging / f"{index:06d}.after").read_bytes(), staging)
    _validate_live_inputs(root, journal)
    _require_applied_outputs(root, journal, include_record=True)
    _durable_write(staging / "complete.pending", (journal["plan_sha256"] + "\n").encode())
    os.replace(staging / "complete.pending", staging / "complete")
    return load(root / RECORD)


def relocation_paths(root: Path) -> dict[str, str]:
    moves = {}
    for filename, before, after in (
        ("relocation_map.jsonl", "from", "to"),
        ("flattening_map.jsonl", "source", "target"),
    ):
        for line in (root / "code/rust/physics_inventory" / filename).read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row[before] != row[after]:
                moves[row[before]] = row[after]
    directory_map = root / "code/rust/math/directory_moves.tsv"
    if directory_map.is_file():
        for line in directory_map.read_text(encoding="utf-8").splitlines()[1:]:
            old, new = line.split("\t")
            moves[old + "/"] = new + "/"
    # This test was registered after the relocation inventories were sealed.
    moves["code/rust/src/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs"] = (
        "code/rust/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs"
    )
    return moves


def current_path(path: str, moves: dict[str, str]) -> str:
    visited = set()
    while path not in visited:
        visited.add(path)
        if path in moves:
            path = moves[path]
            continue
        for parent in Path(path).parents:
            prefix = parent.as_posix() + "/"
            if prefix in moves:
                if prefix in visited:
                    raise ValueError(f"Relocation cycle at {prefix}")
                visited.add(prefix)
                path = moves[prefix] + path[len(prefix):]
                break
        else:
            return path
    raise ValueError(f"Relocation cycle at {path}")


def rewrite_artifact_paths(value, moves: dict[str, str]):
    if isinstance(value, dict):
        return {key: rewrite_artifact_paths(item, moves) for key, item in value.items()}
    if isinstance(value, list):
        return [rewrite_artifact_paths(item, moves) for item in value]
    if isinstance(value, str):
        path, marker, rest = value.partition("#")
        if not marker:
            path, marker, rest = value.partition("::")
        return current_path(path, moves) + marker + rest
    return value


def _compute_plan(root: Path) -> tuple[dict, list[tuple[bytes | None, bytes]]]:
    """Validate every transformation before publishing any live-file replacement."""
    base = _head(root)
    inputs: dict[str, str] = {}
    writes: list[dict] = []
    payloads: list[tuple[bytes | None, bytes]] = []
    planned: dict[str, bytes] = {}
    evidence: dict[str, str] = {}
    payload_bytes = 0

    def original(relative: str) -> bytes:
        path = _inside(root, relative)
        if path.stat().st_size > MAX_FILE_BYTES:
            raise ValueError(f"Repair metadata exceeds its declared file limit: {relative}")
        with path.open("rb") as source:
            raw = source.read(MAX_FILE_BYTES + 1)
        if len(raw) > MAX_FILE_BYTES:
            raise ValueError(f"Repair metadata exceeds its declared file limit: {relative}")
        observed = _sha(raw)
        if relative in inputs and inputs[relative] != observed:
            raise ValueError(f"Repair input changed while planning: {relative}")
        inputs[relative] = observed
        return raw

    def parsed(relative: str):
        return json.loads(original(relative))

    def stage(relative: str, value, *, sorted_keys: bool = True) -> bytes:
        nonlocal payload_bytes
        path = _target(root, relative)
        before = original(relative) if path.exists() else None
        after = _encoded(value, sorted_keys=sorted_keys)
        if len(after) > MAX_FILE_BYTES:
            raise ValueError(f"Repair output exceeds its declared file limit: {relative}")
        if before != after:
            if relative in planned:
                raise ValueError(f"Duplicate planned repair output: {relative}")
            payload_bytes += len(before or b"") + len(after)
            if payload_bytes > MAX_PLAN_BYTES or len(writes) >= MAX_WRITES:
                raise ValueError("Repair exceeds its declared payload limit")
            writes.append({"path": relative, "before_sha256": _sha(before) if before is not None else None,
                           "after_sha256": _sha(after)})
            payloads.append((before, after))
            planned[relative] = after
        return after

    def source_digest(relative: str) -> str:
        path = _inside(root, relative)
        if relative not in inputs:
            inputs[relative] = _physical_digest(path)
        value = _sha(planned[relative]) if relative in planned else inputs[relative]
        evidence[relative] = value
        return value

    for name in ("relocation_map.jsonl", "flattening_map.jsonl"):
        original(f"code/rust/physics_inventory/{name}")
    moves = relocation_paths(root)
    graph = parsed("dag/derivation_dag.json")
    for node in graph["nodes"]:
        node["artifacts"] = rewrite_artifact_paths(node.get("artifacts", {}), moves)
    graph_bytes = stage("dag/derivation_dag.json", graph, sorted_keys=False)
    build_inputs = parsed("dag/build_dag_inputs.json")
    updated_inputs = rewrite_artifact_paths(build_inputs, moves)
    if updated_inputs != build_inputs:
        stage("dag/build_dag_inputs.json", updated_inputs, sorted_keys=False)
    entries = []
    changed_nodes = []
    caches = {}
    for path in sorted((root / "dag/v2/nodes").glob("*/*.json")):
        relative = path.relative_to(root).as_posix()
        node = parsed(relative)
        original_node = json.dumps(node, ensure_ascii=False, sort_keys=True)
        content_changed = False
        for index, artifact in enumerate(node["artifacts"]):
            kind = artifact["kind"]
            if kind not in {"rust_check", "local_disk", "lean_decl"}:
                continue
            field = "path" if kind == "local_disk" else "file"
            old_path = artifact.get(field)
            if not old_path:
                continue
            new_path = current_path(old_path, moves)
            if not _inside(root, new_path).is_file():
                raise ValueError(f"{node['id']}: unresolved {kind} {old_path}")
            hash_field = {
                "rust_check": "bound_sha256",
                "local_disk": "content_sha256",
                "lean_decl": "source_sha256",
            }[kind]
            hash_path = artifact.get("receipt_path") if kind == "rust_check" else None
            old_hash = artifact.get(hash_field)
            actual_hash = source_digest(hash_path or new_path)
            if old_path == new_path and old_hash == actual_hash:
                continue
            status = "IDENTICAL_BYTES" if old_hash == actual_hash else "SOURCE_CHANGED_RE_REVIEW_REQUIRED"
            entries.append({
                "node_id": node["id"],
                "artifact_index": index,
                "kind": kind,
                "previous_path": old_path,
                "current_path": new_path,
                "hash_field": hash_field,
                "previous_sha256": old_hash,
                "current_sha256": actual_hash,
                "hash_path": hash_path or new_path,
                "review_status": status,
            })
            artifact[field] = new_path
            artifact[hash_field] = actual_hash
            if kind == "rust_check":
                crate, target = resolve_rust_crate_target(new_path, caches, root)
                artifact["crate"], artifact["target"] = crate, target
            content_changed |= status != "IDENTICAL_BYTES"
        actual_statement = hashlib.sha256(node["statement"].encode("utf-8")).hexdigest()
        if node["statement_sha256"] != actual_statement:
            entries.append({
                "node_id": node["id"], "kind": "statement_hash",
                "previous_sha256": node["statement_sha256"],
                "current_sha256": actual_statement,
                "review_status": "EXISTING_STATEMENT_REBOUND",
            })
            node["statement_sha256"] = actual_statement
        if content_changed and node["gate_status"] == "APPROVED":
            node["gate_status"] = "NEEDS_RE_REVIEW"
        if json.dumps(node, ensure_ascii=False, sort_keys=True) != original_node:
            node["revision"] += 1
            stage(relative, node)
            changed_nodes.append(node["id"])
    manifest = parsed("dag/v2/manifest.json")
    manifest["migrated_from_v1_sha256"] = _sha(graph_bytes)
    manifest["snapshot_seq"] += 1
    stage("dag/v2/manifest.json", manifest)
    record = {
        "schema_version": "omega_codex.evidence_path_repair/1",
        "source_revision": base,
        "authority_effect": "None",
        "changed_nodes": changed_nodes,
        "status_counts": dict(Counter(entry["review_status"] for entry in entries)),
        "entries": entries,
    }
    stage(RECORD, record)
    for relative, expected in evidence.items():
        if relative in planned and _sha(planned[relative]) != expected:
            raise ValueError(f"Repair would change a bound evidence input: {relative}")
    if len(inputs) > MAX_INPUTS:
        raise ValueError("Repair exceeds its declared input limit")
    journal = {"schema_version": JOURNAL_SCHEMA, "repository_root": root.as_posix(), "source_revision": base,
               "input_sha256": inputs, "writes": writes}
    journal["plan_sha256"] = _journal_digest(journal)
    return journal, payloads


def repair(root: Path) -> dict:
    """Prepare completely, then roll forward a durable, checksummed repair plan.

    A killed or failed application leaves its original preimages and ledger in
    private staging. Retry verifies before/after states and uses the same plan;
    it never reconstructs original bindings from partly repaired node files.
    """
    root = root.resolve()
    staging = _inside(root, JOURNAL_DIRECTORY)
    ready = staging / "journal.json"
    if (root / RECORD).exists() and not ready.exists():
        raise ValueError(f"Repair already recorded at {RECORD}. Run --check.")
    with _repair_lock(staging):
        digest.cache_clear()
        if (staging / "complete").exists():
            raise ValueError(f"Repair already recorded at {RECORD}. Run --check.")
        if ready.exists():
            journal = _load_prepared_plan(root, staging)
        else:
            if (root / RECORD).exists():
                raise ValueError(f"Repair already recorded at {RECORD}. Run --check.")
            journal, payloads = _compute_plan(root)
            _validate_live_inputs(root, journal)
            _stage_plan(root, staging, journal, payloads)
            journal = _load_prepared_plan(root, staging)
        return _apply_prepared_plan(root, staging, journal)


def verify_receipt_update(root: Path, node: dict, artifact: dict, entry: dict, updates: list) -> None:
    """Accept an explicit replacement only after checking both receipts and the new execution closure."""
    matches = [
        update for update in updates
        if update["node_id"] == node["id"]
        and update["artifact_index"] == entry["artifact_index"]
        and update["current_receipt_sha256"] == artifact.get("bound_sha256")
    ]
    if len(matches) != 1 or entry["kind"] != "rust_check":
        raise ValueError(f"Missing unique receipt replacement for {node['id']}")
    update = matches[0]
    if artifact.get("kind") != entry["kind"] or artifact.get("file") != entry["current_path"]:
        raise ValueError(f"Replacement changes the original check identity for {node['id']}")

    def checked_path(relative: str) -> Path:
        path = (root / relative).resolve()
        if not path.is_relative_to(root.resolve()) or path == root.resolve():
            raise ValueError(f"Receipt path outside repository: {relative}")
        return path

    previous = update["previous_receipt_path"]
    current = update["current_receipt_path"]
    if previous != entry["hash_path"] or update["previous_receipt_sha256"] != entry["current_sha256"]:
        raise ValueError(f"Previous receipt binding differs for {node['id']}")
    if hashlib.sha256(checked_path(previous).read_bytes()).hexdigest() != update["previous_receipt_sha256"]:
        raise ValueError(f"Historical receipt bytes differ for {node['id']}")
    receipt_bytes = checked_path(current).read_bytes()
    if artifact.get("receipt_path") != current or hashlib.sha256(receipt_bytes).hexdigest() != update["current_receipt_sha256"]:
        raise ValueError(f"Current receipt binding differs for {node['id']}")
    receipt = json.loads(receipt_bytes)
    if receipt.get("schema") != "omega_codex.gated_execution_receipt/2" or receipt.get("result") != "PASS":
        raise ValueError(f"Replacement receipt did not pass for {node['id']}")
    for field in ("exit_code", "failures", "errors", "skipped"):
        if type(receipt.get(field)) is not int or receipt[field] != 0:
            raise ValueError(f"Replacement receipt has {field} for {node['id']}")
    if type(receipt.get("tests_run")) is not int or receipt["tests_run"] <= 0:
        raise ValueError(f"Replacement receipt has no executed tests for {node['id']}")
    if receipt.get("worktree_clean_for_bound_files") is not True:
        raise ValueError(f"Replacement receipt lacks a clean source revision for {node['id']}")
    commit = receipt.get("commit")
    if not isinstance(commit, str) or len(commit) != 40 or any(c not in "0123456789abcdef" for c in commit):
        raise ValueError(f"Replacement receipt lacks a Git revision for {node['id']}")
    bound = receipt.get("bound_sha256")
    if not isinstance(bound, dict) or not bound or artifact["file"] not in bound:
        raise ValueError(f"Replacement receipt does not bind its check for {node['id']}")
    if receipt.get("check") != artifact["file"]:
        raise ValueError(f"Replacement receipt names another check for {node['id']}")
    if not isinstance(receipt.get("nodes"), list) or node["id"] not in receipt["nodes"]:
        raise ValueError(f"Replacement receipt does not cover {node['id']}")
    for relative, expected in bound.items():
        if hashlib.sha256(checked_path(relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Replacement execution source differs: {relative}")
        committed = subprocess.check_output(["git", "-C", str(root), "show", f"{commit}:{relative}"])
        if hashlib.sha256(committed).hexdigest() != expected:
            raise ValueError(f"Replacement Git source differs: {relative}")


def _receipt_updates(root: Path) -> list[dict]:
    """Read immutable ledger editions; selection remains the strict current-hash guard."""
    directory = root / "dag/v2/receipts"
    paths = []
    original = directory / "receipt_binding_updates.json"
    if original.is_file():
        paths.append((1, original))
    for path in directory.glob("receipt_binding_updates_v*.json"):
        version = re.fullmatch(r"receipt_binding_updates_v([1-9][0-9]*)\.json", path.name)
        if version and int(version[1]) >= 2:
            paths.append((int(version[1]), path))
    updates, identities, paths_by_digest = [], set(), {}
    for _, path in sorted(paths):
        record = load(_inside(root.resolve(), path.relative_to(root).as_posix()))
        if record.get("schema_version") != "omega_codex.receipt_binding_updates/1" or not isinstance(record.get("updates"), list):
            raise ValueError(f"Invalid receipt replacement record: {path.name}")
        for update in record["updates"]:
            if not isinstance(update, dict) or type(update.get("artifact_index")) is not int or update["artifact_index"] < 0:
                raise ValueError(f"Invalid receipt replacement entry: {path.name}")
            for field in ("node_id", "previous_receipt_path", "current_receipt_path"):
                if not isinstance(update.get(field), str) or not update[field]:
                    raise ValueError(f"Invalid receipt replacement {field}: {path.name}")
            for field in ("previous_receipt_path", "current_receipt_path"):
                _inside(root.resolve(), update[field])
            for field in ("previous_receipt_sha256", "current_receipt_sha256"):
                if not isinstance(update.get(field), str) or not re.fullmatch("[0-9a-f]{64}", update[field]):
                    raise ValueError(f"Invalid receipt replacement {field}: {path.name}")
            identity = (update["node_id"], update["artifact_index"], update["current_receipt_sha256"])
            if identity in identities:
                raise ValueError(f"Duplicate current receipt replacement: {identity}")
            identities.add(identity)
            current = update["current_receipt_path"]
            if current in paths_by_digest and paths_by_digest[current] != update["current_receipt_sha256"]:
                raise ValueError(f"Ambiguous current receipt path: {current}")
            paths_by_digest[current] = update["current_receipt_sha256"]
            updates.append(update)
    return updates


def _raw_source_updates(root: Path) -> dict:
    """Index declared legacy Rust source transitions by historical artifact slot."""
    first = _inside(root.resolve(), SOURCE_UPDATES)
    paths = [first] if first.is_file() else []
    for path in sorted(first.parent.glob("raw_source_binding_updates_v*.json")):
        if not re.fullmatch(r"raw_source_binding_updates_v[1-9][0-9]*\.json", path.name):
            raise ValueError(f"Invalid raw source binding edition: {path.name}")
        paths.append(_inside(root.resolve(), path.relative_to(root).as_posix()))
    updates = {}
    for path in paths:
        record = load(path)
        if (record.get("schema_version") != "omega_codex.raw_source_binding_updates/1"
                or record.get("authority_effect") != "None"
                or record.get("preserved_gate_status") != "LEGACY_UNATTESTED"
                or not isinstance(record.get("sources"), list)):
            raise ValueError("Invalid raw source binding record")
        for source in record["sources"]:
            file = _inside(root.resolve(), source["file"])
            kind = source.get("kind", "rust_check")
            if kind == "rust_check":
                valid_identity = all(isinstance(source.get(k), str) and source[k] for k in ("crate", "target"))
            else:
                valid_identity = kind == "local_disk" and source["file"].startswith("code/rust/")
            if (file.suffix != ".rs" or not valid_identity
                    or not isinstance(source.get("bindings"), list) or not source["bindings"]):
                raise ValueError(f"Invalid raw source binding: {file}")
            for binding in source["bindings"]:
                node_id, index = binding["node_id"], binding["artifact_index"]
                if not isinstance(node_id, str) or type(index) is not int or index < 0:
                    raise ValueError(f"Invalid raw source artifact slot: {binding}")
                if (node_id, index) in updates:
                    raise ValueError(f"Duplicate raw source binding: {node_id}[{index}]")
                updates[node_id, index] = source
    return updates


def _verify_raw_source_update(root: Path, node: dict, artifact: dict, entry: dict, source: dict) -> None:
    """A raw source successor carries no execution or review authority."""
    identity = f"{node['id']}[{entry['artifact_index']}]"
    if source.get("kind", "rust_check") == "local_disk":
        expected = {"kind": "local_disk", "role": "tfq_primary_rust_module", "path": source["file"]}
        hash_field = "content_sha256"
    else:
        expected = {"kind": "rust_check", "role": "rust_check",
                    **{k: source[k] for k in ("file", "crate", "target")}}
        hash_field = "bound_sha256"
    if (node["gate_status"] != "LEGACY_UNATTESTED" or entry["kind"] != expected["kind"]
            or entry["hash_field"] != hash_field or "receipt_path" in artifact
            or entry["hash_path"] != entry["current_path"] or entry["current_path"] != source["file"]
            or any(artifact.get(key) != value for key, value in expected.items())):
        raise ValueError(f"Raw source identity or review status differs for {identity}")
    if source["previous_sha256"] != entry["current_sha256"]:
        raise ValueError(f"Raw source predecessor differs for {identity}")
    current = source["current_sha256"]
    if (current == source["previous_sha256"] or current != artifact[hash_field]
            or current != _physical_digest(_inside(root.resolve(), source["file"]))):
        raise ValueError(f"Raw source successor differs for {identity}")


def check(root: Path) -> dict:
    digest.cache_clear()
    record = load(root / RECORD)
    updates = _receipt_updates(root)
    raw_sources = _raw_source_updates(root)
    moves_file = root / "dag/derivations/lean_receipt_relocations.json"
    lean_moves = load(moves_file) if moves_file.is_file() else {}
    nodes = {node["id"]: node for path in (root / "dag/v2/nodes").glob("*/*.json") for node in [load(path)]}
    for node in nodes.values():
        expected = hashlib.sha256(node["statement"].encode("utf-8")).hexdigest()
        if node["statement_sha256"] != expected:
            raise ValueError(f"Statement hash differs for {node['id']}")
        for artifact in node["artifacts"]:
            kind = artifact["kind"]
            if kind not in {"rust_check", "local_disk", "lean_decl"}:
                continue
            path = artifact["path" if kind == "local_disk" else "file"]
            if kind == "lean_decl" and path in lean_moves:
                destination = lean_moves[path]
                if Path(path).suffix != ".lean" or _inside(root.resolve(), destination).suffix != ".lean":
                    raise ValueError(f"Invalid registered Lean source: {destination}")
                path = destination
            bound = artifact.get("receipt_path") if kind == "rust_check" else None
            key = {"rust_check": "bound_sha256", "local_disk": "content_sha256", "lean_decl": "source_sha256"}[kind]
            if not (root / path).is_file() or digest(root / (bound or path)) != artifact.get(key):
                raise ValueError(f"Evidence binding differs for {node['id']}: {path}")
    for entry in record["entries"]:
        if entry["kind"] == "statement_hash":
            continue
        node = nodes[entry["node_id"]]
        artifact = node["artifacts"][entry["artifact_index"]]
        source = raw_sources.pop((node["id"], entry["artifact_index"]), None)
        if source is not None:
            _verify_raw_source_update(root, node, artifact, entry, source)
        elif artifact[entry["hash_field"]] != entry["current_sha256"]:
            verify_receipt_update(root, node, artifact, entry, updates)
        if entry["review_status"] == "SOURCE_CHANGED_RE_REVIEW_REQUIRED" and node["gate_status"] == "APPROVED":
            raise ValueError(f"Changed evidence needs re-review for {entry['node_id']}")
    if raw_sources:
        raise ValueError(f"Raw source bindings missing historical entries: {sorted(raw_sources)}")
    return record


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Apply the one-time repair and record prior bindings")
    args = parser.parse_args()
    record = repair(ROOT) if args.apply else check(ROOT)
    print(json.dumps({"changed_nodes": len(record["changed_nodes"]), "bindings": record["status_counts"]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
