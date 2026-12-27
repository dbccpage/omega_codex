"""Production run state (infrastructure). Layer: infrastructure. Owns checkpoint state, reuse keys, shard classification and manifest verification for production runs. State lives behind this module only (RPO).

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import zlib
from pathlib import Path

from ..domain.detect_pairs import bucket_pairs
from ..domain.export_receipt import parse_export_receipts
from ..domain.generalize import anti_unify
from ..infrastructure.index_builds import ingest_records, upsert_module_build
from ..infrastructure.index_schema import connect, init_db
from ..domain.module_identity import (
    canon_module,
    dependency_fingerprint,
    module_components,
    module_of,
    parse_imports,
)
from ..domain.ir import CHILD_POS, DeclRecord


from .production_archive import BUILD_LABEL, FORMAT_VERSION, NORMAL_FORM, PREMISE_LEAN, ProductionRefusal, RUN_SCHEMA, SCHEMA, canon_record, dumps, environment_digest, load_jsonl, manifest_inventory_problems, pages_cover_exhaustive, verification_report
from .production_discovery import _first_error, _run


def _state_path(out: Path) -> Path:
    return out / "run_state.json"


def checkpoint_resume_valid(path: Path) -> bool:
    """A torn or partial checkpoint is not a resume source."""
    path = Path(path)
    if not path.is_file():
        return False
    text = path.read_text(encoding="utf-8")
    if not text.endswith("\n"):
        return False
    try:
        state = json.loads(text)
    except json.JSONDecodeError:
        return False
    return (isinstance(state, dict) and state.get("schema") == RUN_SCHEMA
            and state.get("checkpoint") == "complete")


def _fresh_state() -> dict:
    return {"schema": RUN_SCHEMA, "modules": {}, "order_exported": [],
            "checkpoint": "complete"}


def _load_state(out: Path) -> dict:
    path = _state_path(out)
    if not path.is_file():
        return _fresh_state()
    if not checkpoint_resume_valid(path):
        raise ProductionRefusal("torn-checkpoint", str(path))
    return json.loads(path.read_text(encoding="utf-8"))


def _save_state(out: Path, state: dict) -> None:
    state["schema"] = RUN_SCHEMA
    state["checkpoint"] = "complete"
    path = _state_path(out)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(dumps(state) + "\n", encoding="utf-8", newline="\n")
    os.replace(temporary, path)


def _reuse_key(info, fingerprint, lean_version, *, exporter_digest,
               environment_digest):
    payload = {
        "source": info["sha256"],
        "closure": fingerprint,
        "toolchain": lean_version,
        "options": ["lean", "-o"],
        "exporter_digest": exporter_digest,
        "environment_digest": environment_digest,
        "export_flags": ["--include-proofs"],
        "format": FORMAT_VERSION,
    }
    return hashlib.sha256(dumps(payload).encode("utf-8")).hexdigest()


def _ingest(db_path, module, rows, info, fingerprint, lean_version, *,
            package, pinned_toolchain):
    conn = connect(str(db_path))
    init_db(conn)
    build_id = upsert_module_build(
        conn, module, source_sha256=info["sha256"], package=package,
        import_closure_digest=fingerprint, pinned_toolchain=pinned_toolchain,
        checked_toolchain=lean_version, compile_status="ok",
        extraction_status="ok")
    records = []
    for row in rows:
        records.append(DeclRecord.from_json(row))
    stats = ingest_records(conn, records, owner="ball", module_build_id=build_id)
    conn.close()
    return stats


def _requeue_resolved_prefix(state, out: Path) -> None:
    """One new attempt after the AlephExternal source junction is present.

    The first failure was the missing prefix. The junction is a different
    repair, so those rows are not an unchanged retry. The marker stops a
    third attempt when the prefix is still unresolved.
    """
    if state.get("requeue_aleph_external"):
        return
    if not (out / "src-root" / "AlephExternal").is_dir():
        return
    marker = "unknown module prefix 'AlephExternal'"
    for row in state.get("modules", {}).values():
        if row.get("status") == "failed" and marker in (row.get("error") or ""):
            row["status"] = "pending"
            row["reuse_key"] = None
            row["repairs"] = int(row.get("repairs") or 1) + 1
    state["requeue_aleph_external"] = True


def _blocked(module, files, failed):
    for dep in files[module]["corpus_imports"]:
        if dep in failed:
            return dep
    return None


def _counts(state):
    modules = state.get("modules") or {}
    exported = [row for row in modules.values() if row.get("status") == "exported"]
    return {
        "discovered": state.get("discovered") or 0,
        "built": sum(1 for row in modules.values() if row.get("status") in {"exported", "failed"}
                     and row.get("compile") == "ok"),
        "exported": len(exported),
        "failed": sum(1 for row in modules.values() if row.get("status") == "failed"),
        "blocked": sum(1 for row in modules.values() if row.get("status") == "blocked"),
        "pending": sum(1 for row in modules.values() if row.get("status") == "pending"),
        "declarations": sum(row.get("declarations") or 0 for row in exported),
        "theorem_bodies": sum(row.get("theorem_bodies") or 0 for row in exported),
        "type_only": sum(1 for row in modules.values() if row.get("proof_policy") == "omitted"),
    }


def _write_reference(out: Path, state: dict) -> list:
    rows = []
    lines = []
    for module in state.get("order_exported") or []:
        rel = state["modules"][module].get("jsonl")
        if not rel:
            continue
        for row in load_jsonl(out / rel):
            rows.append(row)
            lines.append(dumps(canon_record(row)))
    ref = out / "reference.jsonl"
    ref.write_text("\n".join(lines) + ("\n" if lines else ""), encoding="utf-8", newline="\n")
    return rows


def _search(records) -> dict:
    if not records:
        return {"eligible_pairs": 0, "emitted_pairs": 0, "incomplete_recall": False,
                "mode": "all"}
    kinds = tuple(sorted({row.get("kind") for row in records if row.get("kind")}))
    found = bucket_pairs(records, mode="all", include_kinds=kinds)
    if len(records) <= 400:
        page = pages_cover_exhaustive(records, mode="all")
    else:
        page = pages_cover_exhaustive(records[:40], mode="all")
        page["bounded_to"] = 40
    pairs = [
        {"left": pair.left.name, "right": pair.right.name, "same_body": pair.same_body}
        for pair in found["pairs"][:50]
    ]
    return {
        "mode": "all",
        "eligible_pairs": found["eligible_pairs"],
        "emitted_pairs": found["emitted_pairs"],
        "incomplete_recall": found["incomplete_recall"],
        "retrieval": found["retrieval"],
        "pairs_sample": pairs,
        "page_check": page,
        "verified_pairs": 0,
    }


def _investigate(records) -> dict:
    by_name = {}
    for row in records:
        by_name.setdefault(row.get("name"), row)
    admission = by_name.get("Aleph.Report.Admission")
    report = by_name.get("Aleph.Report.Report")
    alias = None
    if admission and report:
        same_type = admission.get("type_tree") == report.get("type_tree")
        alias = {
            "left": "Aleph.Report.Admission",
            "right": "Aleph.Report.Report",
            "type_equal": same_type,
            "body_equal": admission.get("body_tree") == report.get("body_tree"),
            "new_theorem": False,
            "relation": (
                "exact IR alias" if same_type and admission.get("body_tree") == report.get("body_tree")
                else "type agreement; bodies differ" if same_type
                else "distinct types"),
        }
    factors = sorted(name for name in by_name if name and name.endswith("Factors"))
    theorems = [row for row in records
                if row.get("kind") == "theorem" and row.get("body_tree") is not None]
    proof = None
    attempts = 0
    for index, left in enumerate(theorems):
        if proof and proof.get("status") == "proposed":
            break
        for right in theorems[index + 1:index + 6]:
            if left.get("body_tree") == right.get("body_tree"):
                continue
            attempts += 1
            try:
                proposed = anti_unify(left["body_tree"], right["body_tree"])
            except Exception as exc:
                proposed = {
                    "status": "refused",
                    "refusal": type(exc).__name__,
                    "detail": str(exc)[:500],
                    "certified": False,
                    "reconstructs": False,
                }
            proposed["left"] = left.get("name")
            proposed["right"] = right.get("name")
            proposed["certified"] = False
            proposed["lean_replay"] = "not-run"
            proposed["attempt"] = attempts
            proof = proposed
            if attempts >= 8 or proposed.get("status") == "proposed":
                break
        if attempts >= 8:
            break
    return {
        "alias": alias,
        "factors_in_shard": factors,
        "proof_family": proof,
        "new_theorem": False,
    }


def _premise_check(out: Path, module_root: Path, env) -> dict:
    check_dir = out / "checks"
    check_dir.mkdir(parents=True, exist_ok=True)
    source = check_dir / "ProfileTransPremise.lean"
    source.write_text(PREMISE_LEAN, encoding="utf-8", newline="\n")
    toolchain = module_root / "lean-toolchain"
    if toolchain.is_file():
        (check_dir / "lean-toolchain").write_text(
            toolchain.read_text(encoding="utf-8"), encoding="utf-8", newline="\n")
    olean = check_dir / "ProfileTransPremise.olean"
    code, out, err = _run(
        ["lean", "-o", "ProfileTransPremise.olean", "ProfileTransPremise.lean"],
        check_dir, env, check_dir / "premise.log", 120)
    return {
        "file": str(source),
        "olean": str(olean) if olean.is_file() else None,
        "exit": code,
        "ok": code == 0 and olean.is_file(),
        "error": "" if code == 0 else _first_error(out + b"\n" + err),
        "claim": (
            "Local SameProfile shape on carrier [0,1]: w=(1 at 0), "
            "v=zero, u=(1 at 1). The first two pairs agree, the outer "
            "pair does not, and the middle total is 0. Dropping the "
            "positive-middle premise is obstructed by this triple. "
            "This file does not import WeightProfile.lean."
        ),
        "lean_replay_of_weight_profile": "not-run",
    }


def _hash_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _exported_byte_count(out: Path, state: dict) -> int:
    total = 0
    for module in state.get("order_exported") or []:
        rel = (state.get("modules") or {}).get(module, {}).get("jsonl")
        if not rel:
            continue
        path = out / rel
        if path.is_file():
            total += path.stat().st_size
    return total


def _verify_manifest(manifest_path: Path, out: Path) -> dict:
    """Recompute shard digests in a second process. That process is not a
    second implementation, and a hash match is not reconstruction."""
    script = (
        "import hashlib, json, sys\n"
        "from pathlib import Path\n"
        "manifest = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))\n"
        "root = Path(sys.argv[2])\n"
        "bad = []\n"
        "for item in manifest['modules']:\n"
        "    path = root / item['jsonl']\n"
        "    if not path.is_file():\n"
        "        bad.append(item['module'])\n"
        "        continue\n"
        "    digest = hashlib.sha256()\n"
        "    with path.open('rb') as handle:\n"
        "        for chunk in iter(lambda: handle.read(1048576), b''):\n"
        "            digest.update(chunk)\n"
        "    if digest.hexdigest() != item['sha256'] or path.stat().st_size != item['bytes']:\n"
        "        bad.append(item['module'])\n"
        "print(json.dumps({'hash_ok': not bad, 'modules': len(manifest['modules']),"
        "'mismatched': bad[:20]}))\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", script, str(manifest_path), str(out)],
        capture_output=True, timeout=600)
    try:
        payload = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError:
        payload = {"hash_ok": False, "reasons": ["verify-output"],
                   "detail": proc.stderr.decode("utf-8", "replace")[:500]}
    hash_ok = bool(payload.get("hash_ok"))
    payload.update(verification_report(
        byte_integrity=hash_ok,
        record_reconstruction=False,
        kernel_replay=False,
        mathematical_equivalence=False,
        independent_process=True,
        independent_implementation=False,
    ))
    payload["ok"] = hash_ok
    payload["full_verification"] = False
    payload["exit"] = proc.returncode
    return payload


def classify_shards(state, out: Path) -> dict:
    """Build shard rows for the selected current inventory. Missing files
    and digest mismatches are recorded. They are not skipped."""
    modules = state.get("modules") or {}
    selected = state.get("selected_inventory")
    if selected is None:
        selected = list(state.get("order_exported") or [])
    missing = []
    stale = []
    items = []
    inventory = []
    for module in selected:
        info = modules.get(module) or {}
        rel = info.get("jsonl")
        path = out / rel if rel else None
        if path is None or not path.is_file():
            missing.append(module)
            continue
        digest = _hash_file(path)
        size = path.stat().st_size
        expected = info.get("artifact_digest")
        if expected and expected != digest:
            stale.append(module)
            continue
        items.append({
            "module": module,
            "jsonl": rel,
            "sha256": digest,
            "bytes": size,
            "declarations": info.get("declarations") or 0,
            "theorem_bodies": info.get("theorem_bodies") or 0,
        })
        inventory.append({"module": module, "sha256": digest, "bytes": size})
    for module in missing:
        inventory.append({"module": module, "sha256": None, "bytes": None})
    coverage = manifest_inventory_problems(items, inventory)
    return {
        "ok": not missing and not stale and coverage["ok"],
        "missing": missing,
        "stale": stale,
        "items": items,
        "coverage": coverage,
    }


def _finish_sharded(out, state, repo, module_root, env, lean_version, roots) -> tuple:
    """Hash each exported JSONL instead of loading the estate into one archive."""
    classified = classify_shards(state, out)
    if not classified["ok"]:
        counts = _counts(state)
        payload = {
            "schema": SCHEMA,
            "normal_form": NORMAL_FORM,
            "authority_effect": "None",
            "ok": False,
            "full_verification": False,
            "reasons": ["manifest-incomplete"],
            "missing": classified["missing"],
            "stale": classified["stale"],
            "counts": counts,
            "stopped": state.get("stopped"),
        }
        (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
        _save_state(out, state)
        return 1, payload
    items = classified["items"]
    manifest = {
        "schema": "aleph_ir.entrypoints.ball.manifest/v1",
        "normal_form": NORMAL_FORM,
        "encoding": "sharded-jsonl",
        "reason": "pack-deferred-disk",
        "authority_effect": "None",
        "modules": items,
        "preserved_ball": str(out / "archive" / "ball.json"),
    }
    archive_dir = out / "archive"
    archive_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = archive_dir / "manifest.json"
    manifest_path.write_text(dumps(manifest) + "\n", encoding="utf-8", newline="\n")
    verify = _verify_manifest(manifest_path, out)
    premise = _premise_check(out, module_root, env) if roots else None
    counts = _counts(state)
    counts["manifest_modules"] = len(items)
    counts["export_bytes"] = sum(item["bytes"] for item in items)
    incomplete = bool(counts["failed"] or counts["blocked"] or counts["pending"]
                      or state.get("stopped") or not verify.get("ok"))
    payload = {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "authority_effect": "None",
        "ok": bool(verify.get("ok")) and not incomplete,
        "build": BUILD_LABEL,
        "lean_version": lean_version,
        "encoding": "sharded-jsonl",
        "reason": "pack-deferred-disk",
        "archive": str(out / "archive" / "ball.json"),
        "manifest": str(manifest_path),
        "ball_round_trip": "preserved-prior-archive-only",
        "counts": counts,
        "verify": verify,
        "premise_check": premise,
        "search": {"deferred": "disk", "verified_pairs": 0},
        "full_verification": False,
        "stopped": state.get("stopped"),
        "command": "python -m aleph_ir.entrypoints.ball verify --archive <archive> --reference <reference>",
    }
    (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
    _save_state(out, state)
    return (0 if payload["ok"] else 1), payload
