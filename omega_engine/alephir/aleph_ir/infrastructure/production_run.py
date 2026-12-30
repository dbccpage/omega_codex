"""Production run orchestration (infrastructure). Layer: infrastructure. Owns run_production and the run/verify/unpack commands consumed by the Ball entrypoint. Orchestrates discovery, state and archive; owns no format rules itself.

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
from .export_ir_exe import exporter_command, exporter_identity, native_toolchain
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


from .production_archive import TOOLCHAIN, BUILD_LABEL, DEFAULT_RUNTIME_BUDGET_S, DISK_FLOOR, INDEX_BYTE_CAP, NORMAL_FORM, PACK_BYTE_CAP, PRIORITY, ProductionRefusal, SCHEMA, budget_exhausted, canon_record, digest_only_refusal, dumps, environment_digest, exceeds_pack_budget, is_demo_record, load_jsonl, module_export_identity, pack_records, package_ownership, receipt_problem, resume_reuse_decision, unpack_records, verify_archive
from .production_discovery import _compile, _discover, _duplicate_names, _export, _fingerprints, _lean_version, _select, _theorem_holes, _topo
from .production_state import _blocked, _counts, _exported_byte_count, _finish_sharded, _hash_file, _ingest, _investigate, _load_state, _premise_check, _requeue_resolved_prefix, _reuse_key, _save_state, _search, _write_reference


def run_production(out, *, repo, roots, jsonl_paths, module_root, only, limit,
                   resume, budget_s=None, pack_byte_cap=None, started_at=None,
                   now=None) -> tuple:
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    repo = Path(repo) if repo else Path(__file__).resolve().parents[4]
    module_root_path = Path(module_root) if module_root else repo / "fm" / "lean"
    if not module_root_path.is_absolute():
        module_root_path = repo / module_root_path
    state = _load_state(out)
    started = time.time() if started_at is None else started_at
    budget = DEFAULT_RUNTIME_BUDGET_S if budget_s is None else budget_s
    cap = PACK_BYTE_CAP if pack_byte_cap is None else pack_byte_cap

    def clock():
        return time.time() if now is None else now

    if budget_exhausted(started, clock(), budget):
        state["stopped"] = "runtime-budget"
        state["runtime_budget_s"] = budget
        payload = {
            "schema": SCHEMA,
            "ok": False,
            "full_verification": False,
            "reasons": ["runtime-budget"],
            "stopped": "runtime-budget",
            "runtime_budget_s": budget,
            "authority_effect": "None",
        }
        (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
        _save_state(out, state)
        return 1, payload
    if resume and not roots:
        roots = state.get("roots") or []
    if not roots and not jsonl_paths:
        raise ProductionRefusal("missing-real-input")
    lean_version = ""
    env = os.environ.copy()
    olean_root = out / "olean"
    lean_path = [str(olean_root)]
    extra_sources = out / "src-root"
    if extra_sources.is_dir():
        lean_path.append(str(extra_sources))
    env["LEAN_PATH"] = os.pathsep.join(lean_path)
    files = {}
    fingerprints = {}
    order = []
    if roots:
        if shutil.disk_usage(out).free < DISK_FLOOR:
            raise ProductionRefusal("disk-pressure", str(shutil.disk_usage(out).free))
        lean_version = _lean_version(module_root_path)
        # Native aleph-export-ir when this pipeline's toolchain is the one it is
        # built with; otherwise the interpreted source under the PATH `lean`
        # (an .olean is readable only by its own toolchain).
        exporter = (exporter_command() if TOOLCHAIN in native_toolchain()
                    else exporter_command(interpreted=True))
        discovered = _discover(repo, module_root_path, list(roots))
        files = _select(discovered, only)
        fingerprints = _fingerprints(files)
        order = _topo(files)
        cyclic = sorted(set(files) - set(order))
        state["discovered"] = len(discovered)
        state["selected"] = len(files)
        state["roots"] = list(roots)
        state["repo"] = str(repo)
        state["lean_version"] = lean_version
        state["build"] = BUILD_LABEL
        for module in cyclic:
            state["modules"][module] = {
                "status": "blocked", "reason": "cycle", "declarations": 0,
                "theorem_bodies": 0,
            }
        front = [name for name in PRIORITY if name in files]
        rest = [name for name in order if name not in front]
        # front is already in dependency order.
        order = [name for name in front if name in set(order)] + rest
        _requeue_resolved_prefix(state, out)
        failed = {name for name, row in state["modules"].items() if row.get("status") == "failed"}
        processed = 0
        exporter_digest = exporter_identity(exporter)["sha256"] or "missing"
        env_digest = environment_digest(env)
        state["exporter_digest"] = exporter_digest
        state["environment_digest"] = env_digest
        for module in order:
            if limit is not None and processed >= limit:
                state["modules"].setdefault(module, {"status": "pending", "declarations": 0,
                                                    "theorem_bodies": 0})
                continue
            if budget_exhausted(started, clock(), budget):
                state["stopped"] = "runtime-budget"
                break
            if shutil.disk_usage(out).free < DISK_FLOOR:
                state["stopped"] = "disk-pressure"
                break
            info = files[module]
            key = _reuse_key(
                info, fingerprints[module], lean_version,
                exporter_digest=exporter_digest, environment_digest=env_digest)
            previous = state["modules"].get(module) or {}
            artifact_path = out / previous["jsonl"] if previous.get("jsonl") else None
            artifact_digest = (_hash_file(artifact_path)
                               if artifact_path is not None and artifact_path.is_file()
                               else "missing")
            decision = resume_reuse_decision(
                previous,
                exporter_digest=exporter_digest,
                dependency_digest=fingerprints[module],
                environment_digest=env_digest,
                artifact_digest=artifact_digest,
            )
            if previous.get("status") == "exported" and decision["accept"]:
                continue
            # An unchanged failure is not a second repair. A new source,
            # closure, or toolchain changes the key and allows one new attempt.
            if previous.get("status") == "failed" and previous.get("reuse_key") == key:
                failed.add(module)
                continue
            blocker = _blocked(module, files, failed)
            if blocker:
                state["modules"][module] = {
                    "status": "blocked", "reason": f"dependency:{blocker}",
                    "declarations": 0, "theorem_bodies": 0, "reuse_key": key,
                }
                continue
            missing_dep = next((dep for dep in info["corpus_imports"]
                                if (state["modules"].get(dep) or {}).get("status") != "exported"),
                               None)
            if missing_dep:
                state["modules"][module] = {
                    "status": "blocked", "reason": f"dependency-not-exported:{missing_dep}",
                    "declarations": 0, "theorem_bodies": 0,
                }
                continue
            processed += 1
            identity = module_export_identity(module)
            log = out / identity["log"]
            ok, olean, error = _compile(module_root_path, info, olean_root, log, env)
            if not ok:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "failed", "error": error,
                    "repairs": 1, "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            jsonl_rel = identity["jsonl"]
            jsonl_path = out / jsonl_rel
            export_log = log.with_suffix(".export.log")
            text, receipt, export_error = _export(
                module_root_path, exporter, module, olean, jsonl_path, export_log, env, True)
            proof_policy = "included"
            if text is None:
                text, receipt, export_error = _export(
                    module_root_path, exporter, module, olean, jsonl_path, export_log, env, False)
                proof_policy = "omitted"
            problem = (receipt_problem(receipt, module=module, artifact=olean,
                                       proof_policy=proof_policy)
                       if text is not None else "export-failed")
            if text is None or problem:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": export_error or problem,
                    "repairs": 1 if proof_policy == "omitted" else 0,
                    "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            try:
                rows = load_jsonl(jsonl_path)
            except ProductionRefusal as exc:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": exc.code,
                    "detail": (exc.detail or "")[:500],
                    "declarations": 0, "theorem_bodies": 0,
                    "build": BUILD_LABEL, "reuse_key": key,
                }
                _save_state(out, state)
                continue
            if len(rows) != receipt.get("records_emitted"):
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": "count-mismatch",
                    "declarations": len(rows), "theorem_bodies": 0,
                    "build": BUILD_LABEL,
                }
                _save_state(out, state)
                continue
            dups = _duplicate_names(rows)
            holes = _theorem_holes(rows) if proof_policy == "included" else []
            if dups:
                failed.add(module)
                state["modules"][module] = {
                    "status": "failed", "compile": "ok", "error": "duplicate-identity",
                    "duplicates": dups[:20], "declarations": len(rows),
                    "theorem_bodies": 0, "build": BUILD_LABEL,
                }
                _save_state(out, state)
                continue
            index_status = "ok"
            ownership = package_ownership(module_root_path / info["rel"], module_root_path)
            db_path = out / "index.sqlite"
            if db_path.is_file() and db_path.stat().st_size >= INDEX_BYTE_CAP:
                index_status = "skipped-disk"
            else:
                try:
                    _ingest(db_path, module, rows, info, fingerprints[module], lean_version,
                            package=ownership["package"],
                            pinned_toolchain=ownership["pinned_toolchain"])
                except Exception as exc:
                    failed.add(module)
                    state["modules"][module] = {
                        "status": "failed", "compile": "ok", "error": f"ingest:{type(exc).__name__}",
                        "declarations": len(rows), "theorem_bodies": 0,
                    }
                    _save_state(out, state)
                    continue
            bodies = sum(1 for row in rows
                         if row.get("kind") == "theorem" and row.get("body_tree") is not None)
            if module not in state["order_exported"]:
                state["order_exported"].append(module)
            state["modules"][module] = {
                "status": "exported",
                "compile": "ok",
                "reuse_key": key,
                "exporter_digest": exporter_digest,
                "dependency_digest": fingerprints[module],
                "environment_digest": env_digest,
                "artifact_digest": _hash_file(jsonl_path),
                "artifact_bytes": jsonl_path.stat().st_size,
                "package": ownership["package"],
                "pinned_toolchain": ownership["pinned_toolchain"],
                "module_canon": identity["canon"],
                "jsonl": jsonl_rel,
                "olean": str(olean),
                "declarations": len(rows),
                "theorem_bodies": bodies,
                "missing_theorem_bodies": holes,
                "proof_policy": proof_policy,
                "proof_claim": "restricted" if holes or proof_policy == "omitted" else "extracted",
                "build": BUILD_LABEL,
                "compiler_identity": receipt.get("compiler_identity"),
                "external_imports": info["external_imports"],
                "index": index_status,
            }
            _save_state(out, state)
        for module in order:
            state["modules"].setdefault(module, {
                "status": "pending", "declarations": 0, "theorem_bodies": 0,
            })
    exported_bytes = _exported_byte_count(out, state)
    jsonl_sizes = []
    if jsonl_paths:
        for raw in jsonl_paths:
            path = Path(raw)
            if not path.is_file():
                raise ProductionRefusal("missing-real-input", str(raw))
            jsonl_sizes.append(path.stat().st_size)
        if exceeds_pack_budget([exported_bytes, *jsonl_sizes], cap):
            raise ProductionRefusal("pack-budget", str(cap))
    elif exported_bytes > cap:
        return _finish_sharded(
            out, state, repo, module_root_path, env, lean_version, bool(roots))
    rows = []
    if jsonl_paths:
        for raw in jsonl_paths:
            loaded = load_jsonl(Path(raw))
            if not loaded:
                raise ProductionRefusal("empty-export", str(raw))
            if any(is_demo_record(row) for row in loaded):
                raise ProductionRefusal("demo-receipt", str(raw))
            rows.extend(loaded)
    built_rows = _write_reference(out, state) if state.get("order_exported") else []
    rows = built_rows + rows
    if not rows:
        counts = _counts(state)
        return 1, {
            "schema": SCHEMA,
            "ok": False,
            "reasons": ["empty-export"],
            "counts": counts,
            "stopped": state.get("stopped"),
            "authority_effect": "None",
        }
    try:
        archive, account, packed = pack_records(rows)
    except ProductionRefusal as exc:
        counts = _counts(state)
        payload = {
            "schema": SCHEMA,
            "ok": False,
            "reasons": [exc.code],
            "detail": exc.detail,
            "counts": counts,
            "stopped": state.get("stopped"),
            "authority_effect": "None",
        }
        (out / "result.json").write_text(
            dumps(payload) + "\n", encoding="utf-8", newline="\n")
        _save_state(out, state)
        return 1, payload
    archive_path = out / "archive" / "ball.json"
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    archive_path.write_bytes(packed)
    reference = out / "reference.jsonl"
    if jsonl_paths and not built_rows:
        reference.write_bytes(
            ("".join(dumps(canon_record(row)) + "\n" for row in rows)).encode("utf-8"))
    elif jsonl_paths and built_rows:
        extra = "".join(dumps(canon_record(row)) + "\n" for row in rows[len(built_rows):])
        with reference.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(extra)
    search = _search(rows)
    investigation = _investigate(rows)
    premise = None
    if roots:
        premise = _premise_check(out, module_root_path, env)
    verify = _independent_verify(repo, archive_path, reference)
    counts = _counts(state)
    counts["packed"] = archive.get("declaration_count")
    counts["decoded"] = verify.get("declarations")
    counts["searched_candidates"] = search.get("emitted_pairs")
    incomplete = bool(counts["failed"] or counts["blocked"] or counts["pending"]
                      or state.get("stopped") or not verify.get("ok"))
    payload = {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "authority_effect": "None",
        "ok": bool(verify.get("ok")) and not incomplete,
        "build": BUILD_LABEL,
        "lean_version": lean_version,
        "archive": str(archive_path),
        "reference": str(reference),
        "counts": counts,
        "bytes": account,
        "search": search,
        "investigation": {
            "alias": investigation.get("alias"),
            "factors_in_shard": investigation.get("factors_in_shard"),
            "proof_family_status": (investigation.get("proof_family") or {}).get("status"),
            "proof_family_left": (investigation.get("proof_family") or {}).get("left"),
            "proof_family_right": (investigation.get("proof_family") or {}).get("right"),
            "proof_family_refusal": (investigation.get("proof_family") or {}).get("refusal"),
            "new_theorem": False,
        },
        "premise_check": premise,
        "verify": verify,
        "stopped": state.get("stopped"),
        "runtime_budget_s": budget,
        "full_verification": False,
        "command": "python -m aleph_ir.entrypoints.ball verify --archive <archive> --reference <reference>",
    }
    (out / "investigation.json").write_text(
        dumps(investigation) + "\n", encoding="utf-8", newline="\n")
    (out / "result.json").write_text(dumps(payload) + "\n", encoding="utf-8", newline="\n")
    _save_state(out, state)
    return (0 if payload["ok"] else 1), payload


def _independent_verify(repo: Path, archive: Path, reference: Path) -> dict:
    ball_root = repo / "omega_engine/alephir"
    proc = subprocess.run(
        [sys.executable, "-m", "aleph_ir.entrypoints.ball", "verify",
         "--archive", str(archive), "--reference", str(reference)],
        cwd=str(ball_root), capture_output=True, timeout=1800)
    try:
        payload = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError:
        payload = {"ok": False, "reasons": ["verify-output"],
                   "detail": proc.stderr.decode("utf-8", "replace")[:500]}
    payload["exit"] = proc.returncode
    payload["independent_process"] = True
    payload["independent_implementation"] = False
    payload["kernel_replay"] = False
    payload["mathematical_equivalence"] = False
    payload["full_verification"] = False
    return payload


def run_command(args) -> tuple:
    try:
        resume = args.command == "resume" or args.resume
        return run_production(
            args.out,
            repo=args.repo,
            roots=list(args.root or []),
            jsonl_paths=list(getattr(args, "jsonl", None) or []),
            module_root=args.module_root,
            only=list(args.module or []),
            limit=args.limit,
            resume=resume,
            budget_s=getattr(args, "budget_seconds", None),
            pack_byte_cap=getattr(args, "pack_byte_cap", None),
        )
    except ProductionRefusal as exc:
        return 2 if exc.code in {"missing-real-input", "demo-receipt", "empty-export",
                                 "wrong-toolchain", "digest-only", "pack-budget",
                                 "torn-checkpoint"} else 1, {
            "ok": False,
            "reasons": [exc.code],
            "detail": exc.detail,
            "authority_effect": "None",
        }


def verify_command(args) -> tuple:
    if getattr(args, "digest_only", False):
        return 2, digest_only_refusal()
    archive = getattr(args, "archive", None)
    reference = getattr(args, "reference", None)
    out = getattr(args, "out", None)
    if out and not archive:
        out_path = Path(out)
        archive = out_path / "archive" / "ball.json"
        reference = reference or out_path / "reference.jsonl"
        workload = out_path / "00-workload.json"
        if workload.is_file():
            data = json.loads(workload.read_text(encoding="utf-8"))
            if data.get("extraction") == "supplied-demo":
                return 1, {"ok": False, "reasons": ["demo-receipt"]}
        if not Path(archive).is_file() or not Path(reference).is_file():
            return 2, {"ok": False, "reasons": ["digest-only"]}
    if not archive or not reference:
        return 2, {"ok": False, "reasons": ["digest-only"]}
    result = verify_archive(archive, reference)
    return (0 if result["ok"] else 1), result


def unpack_command(args) -> tuple:
    try:
        archive = json.loads(Path(args.archive).read_text(encoding="utf-8"))
        rows = unpack_records(archive)
    except ProductionRefusal as exc:
        return 1, {"ok": False, "reasons": [exc.code], "detail": exc.detail}
    except (OSError, json.JSONDecodeError) as exc:
        return 1, {"ok": False, "reasons": ["corrupt-archive"], "detail": str(exc)}
    path = Path(args.out)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(dumps(row) + "\n" for row in rows),
                    encoding="utf-8", newline="\n")
    return 0, {"ok": True, "declarations": len(rows), "out": str(path)}
