"""Production discovery (infrastructure). Layer: infrastructure. Owns Lean source discovery, fingerprinting, topological selection and per-module compile/export. Does NOT decide reuse or write run state.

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
from ..domain.export_ir_v2 import UNRESOLVED_KIND, consumer_kind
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


from .production_archive import ProductionRefusal, TOOLCHAIN


def _resolve_root(repo: Path, module_root: Path, root) -> Path:
    path = Path(root)
    if path.is_absolute() and path.is_dir():
        return path
    for candidate in (repo / path, module_root / path):
        if candidate.is_dir():
            return candidate
    raise ProductionRefusal("missing-real-input", str(root))


def _discover(repo: Path, module_root: Path, roots: list) -> dict:
    files = {}
    for root in roots:
        root_path = _resolve_root(repo, module_root, root)
        if not root_path.is_dir():
            raise ProductionRefusal("missing-real-input", str(root))
        for path in root_path.rglob("*.lean"):
            if not path.is_file():
                continue
            rel = path.relative_to(module_root).as_posix()
            module = module_of(rel)
            data = path.read_bytes()
            text = data.decode("utf-8", "replace")
            files[module] = {
                "module": module,
                "rel": rel,
                "imports": parse_imports(text),
                "sha256": hashlib.sha256(data).hexdigest(),
                "bytes": len(data),
            }
    by_canon = {}
    for module in files:
        by_canon.setdefault(canon_module(module), module)
    for info in files.values():
        corpus = []
        external = []
        for raw in info["imports"]:
            key = canon_module(raw)
            if key in by_canon:
                corpus.append(by_canon[key])
            else:
                external.append(raw)
        info["corpus_imports"] = corpus
        info["external_imports"] = external
    return files


def _fingerprints(files) -> dict:
    cache = {}
    visiting = set()

    def walk(module):
        if module in cache:
            return cache[module]
        if module in visiting:
            cache[module] = dependency_fingerprint("cycle:" + module, ())
            return cache[module]
        visiting.add(module)
        info = files[module]
        children = []
        for child in info["corpus_imports"]:
            children.append((child, walk(child)))
        for name in info["external_imports"]:
            children.append((name, "external"))
        cache[module] = dependency_fingerprint(info["sha256"], children)
        visiting.remove(module)
        return cache[module]

    for module in files:
        walk(module)
    return cache


def _topo(files) -> list:
    indeg = {module: 0 for module in files}
    kids = {module: [] for module in files}
    for module, info in files.items():
        for dep in info["corpus_imports"]:
            if dep in files:
                indeg[module] += 1
                kids[dep].append(module)
    ready = sorted(module for module, degree in indeg.items() if degree == 0)
    order = []
    while ready:
        module = ready.pop(0)
        order.append(module)
        nxt = []
        for kid in kids[module]:
            indeg[kid] -= 1
            if indeg[kid] == 0:
                nxt.append(kid)
        if nxt:
            ready.extend(nxt)
            ready.sort()
    return order


def _select(files, only) -> dict:
    if not only:
        return files
    want = set()
    stack = []
    by_canon = {canon_module(module): module for module in files}
    for name in only:
        stack.append(by_canon.get(canon_module(name), name))
    while stack:
        module = stack.pop()
        if module in want or module not in files:
            continue
        want.add(module)
        stack.extend(files[module]["corpus_imports"])
    return {module: files[module] for module in want}


def _lean_version(cwd: Path) -> str:
    proc = subprocess.run(
        ["lean", "--version"], cwd=str(cwd), capture_output=True, timeout=60)
    text = proc.stdout.decode("utf-8", "replace").strip()
    if proc.returncode != 0 or TOOLCHAIN not in text:
        raise ProductionRefusal("wrong-toolchain", text or proc.stderr.decode("utf-8", "replace"))
    return text


def _run(cmd, cwd, env, log_path, timeout, log_stdout=True):
    log_path.parent.mkdir(parents=True, exist_ok=True)
    try:
        proc = subprocess.run(
            cmd, cwd=str(cwd), env=env, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        blob = (exc.stdout or b"")[:4000] + b"\n" + (exc.stderr or b"") + b"\ntimeout\n"
        log_path.write_bytes(blob)
        return 124, b"", b"timeout"
    out = proc.stdout or b""
    err = proc.stderr or b""
    if log_stdout:
        blob = out + b"\n" + err
    elif proc.returncode != 0:
        blob = out[:4000] + b"\n" + err
    else:
        blob = err
    log_path.write_bytes(blob or b"")
    return proc.returncode, out, err


def _first_error(blob: bytes) -> str:
    for line in blob.decode("utf-8", "replace").splitlines():
        text = line.strip()
        if text and not text.startswith("warning:"):
            return text[:500]
    return "no-error-line"


def _compile(module_root, info, olean_root, log_path, env):
    olean = olean_root / Path(info["rel"]).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "-o", str(olean), info["rel"]]
    code, out, err = _run(cmd, module_root, env, log_path, 180)
    if code == 0 and olean.is_file():
        return True, olean, ""
    text = (out + b"\n" + err).decode("utf-8", "replace")
    if olean.is_file() and ("different version" in text or "invalid object" in text):
        olean.unlink()
        code, out, err = _run(cmd, module_root, env, log_path, 180)
        if code == 0 and olean.is_file():
            return True, olean, ""
    return False, olean, _first_error(out + b"\n" + err)


def _export(module_root, exporter, module, olean, jsonl_path, log_path, env, proofs):
    """`exporter` is a command prefix from `export_ir_exe.exporter_command`."""
    # --pairs (first): environment mode, with census, attributes and the
    # private view; `--module M FILE` would be scan mode, which has neither
    # (ALEPHIR_REFACTOR_002 F03).
    cmd = [*exporter, "--pairs"]
    if proofs:
        cmd.append("--include-proofs")
    cmd.extend([module, str(olean)])
    code, out, err = _run(cmd, module_root, env, log_path, 180, log_stdout=False)
    if code != 0:
        return None, None, _first_error(out + b"\n" + err)
    try:
        text = out.decode("utf-8")
    except UnicodeDecodeError as exc:
        return None, None, f"export-not-utf8: {exc}"
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    jsonl_path.write_text(text if text.endswith("\n") or not text else text + "\n",
                          encoding="utf-8", newline="\n")
    receipts = parse_export_receipts(err.decode("utf-8", "replace"))
    if len(receipts) > 1:
        return text, None, f"duplicate-export-receipt: {len(receipts)}"
    receipt = receipts[0] if receipts else None
    return text, receipt, ""


def _theorem_holes(rows):
    missing = []
    for row in rows:
        # A public-stub record (kind "unresolved") may be a theorem whose body
        # was not exported: it is a hole, never an axiom.
        if consumer_kind(row) in ("theorem", UNRESOLVED_KIND) and row.get("body_tree") is None:
            missing.append(row.get("name"))
    return missing


def _duplicate_names(rows):
    seen = {}
    dups = []
    for index, row in enumerate(rows):
        key = (row.get("module"), row.get("name"))
        if key in seen:
            dups.append(key[1])
        seen[key] = index
    return dups
