"""Production Ball path. AuthorityEffect: None.

A run reads a checkout or validated JSONL, builds with the pinned Lean
when asked, exports through ExportIR, and writes an archive that unpacks
without the source database. A missing input, a demo receipt, and an
empty export are refusals. Digest agreement alone is not a passing check.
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
from ..domain.export_ir_v2 import V2_REQUIRED_FIELDS, UnsupportedRecordAuthority, check_record_schema, consumer_kind
from ..domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA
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

FORMAT_VERSION = "ball-nf/v1"


SCHEMA = "aleph_ir.entrypoints.ball/v1"


NORMAL_FORM = "AlephIR.BallNormalForm"


TOOLCHAIN = "4.33.0"


EXPORTER = "fm/lean/AlephIR/ExportIR.lean"  # source of both exporter forms


BUILD_LABEL = "direct-lean-4.33.0"


DEFAULT_RUNTIME_BUDGET_S = 6 * 60 * 60


DISK_FLOOR = 2 * 1024 ** 3


RUN_SCHEMA = "aleph_ir.entrypoints.ball.run/v1"


PACK_BYTE_CAP = 80 * 1024 * 1024


INDEX_BYTE_CAP = 1024 ** 3


FIELDS = (
    "schema_version", "module", "source_file", "name", "kind",
    "level_params", "type_tree", "body_tree", "type_binders",
    "body_binders", "deps_type", "deps_body", "extra",
)


ERASED_BY_EXPORT = (
    "binder names inside type_tree and body_tree",
    "Expr.mdata payloads",
    "metavariable identity",
)


PRIORITY = (
    "Aleph.«0.0.0.0.0.Mark»",
    "Aleph.«0.0.0.0.1.Relation»",
    "Aleph.«0.0.0.0.2.Reports»",
    "Aleph.«0.0.0.0.3.Obstruction»",
)


class ProductionRefusal(Exception):
    def __init__(self, code, detail=""):
        super().__init__(code if not detail else f"{code}: {detail}")
        self.code = code
        self.detail = detail


def budget_exhausted(started_at, now, budget_s=None) -> bool:
    """Wall-clock budget from the run start. A calendar date is not a stop."""
    limit = DEFAULT_RUNTIME_BUDGET_S if budget_s is None else budget_s
    return float(now) >= float(started_at) + float(limit)


def environment_digest(env: dict) -> str:
    """Digest of the Lean environment bindings that change an export."""
    keys = ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SYSROOT")
    lines = [f"{key}={env.get(key, '')}" for key in keys]
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


def resume_reuse_decision(stored, *, exporter_digest, dependency_digest,
                          environment_digest, artifact_digest) -> dict:
    """Accept reuse only when exporter, dependency, environment, and artifact
    content digests match. An existing path or an exporter path string is
    not a match."""
    reasons = []
    current = {
        "exporter": exporter_digest,
        "dependency": dependency_digest,
        "environment": environment_digest,
        "artifact": artifact_digest,
    }
    for label, value in current.items():
        if stored.get(f"{label}_digest") != value:
            reasons.append(f"{label}-digest")
    path_only = bool(stored.get("jsonl") or stored.get("exporter")) and (
        "artifact_digest" not in stored or "exporter_digest" not in stored)
    return {"accept": not reasons, "reasons": reasons, "path_only": path_only}


def module_export_identity(name: str) -> dict:
    """Structured module identity. Distinct component lists stay distinct
    after a flatten that would otherwise share one filename."""
    canon = canon_module(name)
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return {
        "canon": canon,
        "components": list(module_components(name)),
        "digest": digest,
        "flat": name.replace("«", "").replace("»", "").replace(".", "_"),
        "jsonl": f"export/{digest}.jsonl",
        "log": f"logs/{digest}.compile.log",
    }


def verification_report(*, byte_integrity, record_reconstruction, kernel_replay,
                        mathematical_equivalence, independent_process,
                        independent_implementation) -> dict:
    """Byte integrity, reconstruction, kernel replay, and mathematical
    equivalence are separate. An independent process is not an
    independently implemented verifier."""
    byte_integrity = bool(byte_integrity)
    record_reconstruction = bool(record_reconstruction)
    kernel_replay = bool(kernel_replay)
    mathematical_equivalence = bool(mathematical_equivalence)
    digest_only = (byte_integrity and not record_reconstruction
                   and not kernel_replay and not mathematical_equivalence)
    full = (byte_integrity and record_reconstruction and kernel_replay
            and mathematical_equivalence)
    return {
        "byte_integrity": byte_integrity,
        "record_reconstruction": record_reconstruction,
        "kernel_replay": kernel_replay,
        "mathematical_equivalence": mathematical_equivalence,
        "digest_only": digest_only,
        "full_verification": full,
        "independent_process": bool(independent_process),
        "independent_implementation": bool(independent_implementation),
    }


def digest_only_refusal() -> dict:
    report = verification_report(
        byte_integrity=False,
        record_reconstruction=False,
        kernel_replay=False,
        mathematical_equivalence=False,
        independent_process=False,
        independent_implementation=False,
    )
    report["digest_only"] = True
    report["full_verification"] = False
    report["ok"] = False
    report["reasons"] = ["digest-only"]
    report["authority_effect"] = "None"
    return report


def archive_contract_problems(archive: dict) -> list:
    """Schema, declared count, toolchain, and authority are part of the
    archive contract. Record reconstruction does not replace them."""
    reasons = []
    if archive.get("schema") != SCHEMA:
        reasons.append("schema")
    if archive.get("encoding") == "literal":
        actual = len(archive.get("records") or [])
    else:
        actual = len(archive.get("declarations") or [])
    if archive.get("declaration_count") != actual:
        reasons.append("declared-count")
    toolchain = archive.get("toolchain")
    if not isinstance(toolchain, str) or not toolchain.strip():
        reasons.append("toolchain")
    if archive.get("authority_effect") != "None":
        reasons.append("authority")
    return reasons


def manifest_inventory_problems(items, inventory) -> dict:
    """The manifest must cover the selected current inventory. A missing
    shard and a shard whose digest differs are refusals."""
    present = {}
    for item in items:
        present.setdefault(item.get("module"), item)
    missing = []
    stale = []
    for row in inventory:
        module = row["module"]
        got = present.get(module)
        if got is None:
            missing.append(module)
            continue
        if got.get("sha256") != row.get("sha256") or got.get("bytes") != row.get("bytes"):
            stale.append(module)
    return {"ok": not missing and not stale, "missing": missing, "stale": stale}


def exceeds_pack_budget(sizes, cap) -> bool:
    total = 0
    for size in sizes:
        total += int(size)
        if total > int(cap):
            return True
    return False


def _package_name_toml(text: str) -> str:
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or "=" not in stripped:
            continue
        key, value = stripped.split("=", 1)
        if key.strip() == "name":
            return value.strip().strip('"').strip("'")
    return ""


def _package_name_lean(text: str) -> str:
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("package "):
            parts = stripped.split()
            if len(parts) >= 2:
                return parts[1].strip('"').strip("'")
    return ""


def package_ownership(source: Path, stop: Path) -> dict:
    """Package name and pinned toolchain from the lakefile and
    lean-toolchain that own ``source``. An absent lakefile stays an empty
    package. The name Aleph is not filled in."""
    package = ""
    toolchain = ""
    stop_resolved = Path(stop).resolve()
    current = Path(source).resolve()
    if current.is_file():
        current = current.parent
    seen = set()
    while current not in seen:
        seen.add(current)
        if not package:
            toml = current / "lakefile.toml"
            lean = current / "lakefile.lean"
            if toml.is_file():
                package = _package_name_toml(toml.read_text(encoding="utf-8"))
            elif lean.is_file():
                package = _package_name_lean(lean.read_text(encoding="utf-8"))
        if not toolchain:
            pin = current / "lean-toolchain"
            if pin.is_file():
                toolchain = pin.read_text(encoding="utf-8").strip()
        if current == stop_resolved or current.parent == current:
            break
        if stop_resolved != current and stop_resolved not in current.parents:
            break
        current = current.parent
    return {"package": package, "pinned_toolchain": toolchain}


def dumps(obj) -> str:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                      sort_keys=True)


ARCHIVE_PROJECTION = "aleph_ir.archive_projection/v1"
PROJECTION_KEYS = FIELDS + ("projection",)


def project_export_record(row: dict) -> dict:
    """Export record -> archive projection.

    Three shapes are kept apart (ALEPHIR_REFACTOR_002 F01):

    * export record: what `aleph-export-ir` emits (v0/v1, or a full
      export-ir-v2 record checked by `check_record_schema`);
    * archive projection: `FIELDS` only, kind read through `consumer_kind`
      (a public stub is "unresolved"); a projection of a v2 record carries
      `projection: ARCHIVE_PROJECTION` because it is no longer a valid v2
      record and must never be read as one;
    * reconstructed record: what `unpack_records` returns, a projection.

    The v2 fields left out are listed in the envelope under
    `not_archived_v2_fields`.
    """
    try:
        version = check_record_schema(row)
    except UnsupportedRecordAuthority as exc:
        raise ProductionRefusal("unsupported-record", str(exc)) from exc
    out = {key: row.get(key) for key in FIELDS}
    out["kind"] = consumer_kind(row)
    if version >= 2:
        out["projection"] = ARCHIVE_PROJECTION
    return out


def canon_projection(row: dict) -> dict:
    """Validated archive projection (from an archive or reference.jsonl)."""
    marker = row.get("projection")
    if marker != ARCHIVE_PROJECTION:
        raise ProductionRefusal("corrupt-archive", f"unknown projection {marker!r}")
    extra = set(row) - set(PROJECTION_KEYS)
    if extra:
        raise ProductionRefusal("corrupt-archive", f"projection has fields {sorted(extra)}")
    if row.get("schema_version") != 2:
        raise ProductionRefusal("corrupt-archive", "projection inconsistent with export-ir-v2")
    return {key: row.get(key) for key in PROJECTION_KEYS}


def canon_record(row: dict) -> dict:
    """Archive projection of an export record, or a validated projection."""
    if "projection" in row:
        return canon_projection(row)
    return project_export_record(row)


def is_demo_record(row: dict) -> bool:
    file_name = str(row.get("source_file") or row.get("file") or "")
    norm = file_name.replace("\\", "/")
    if norm.startswith("demo/") or "/demo/" in f"/{norm}":
        return True
    if row.get("name") in {"Aleph.left", "Math.right"} and row.get("module") in {
            "Aleph.F", "Math.G"}:
        return True
    return False


def load_jsonl(path: Path) -> list:
    text = path.read_text(encoding="utf-8")
    rows = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ProductionRefusal(
                "truncated-export", f"{path}:{line_no}: {exc.msg}") from exc
        if not isinstance(row, dict) or "name" not in row or "type_tree" not in row:
            raise ProductionRefusal("count-mismatch", f"{path}:{line_no}")
        rows.append(row)
    return rows


def receipt_problem(receipt, toolchain=TOOLCHAIN, *, module=None, artifact=None,
                    proof_policy=None):
    """First problem with an export receipt, or None.

    With `module`/`artifact` the receipt also goes through the shared
    `export_provenance.validate_receipt` (digest recomputed, every present
    shard hashed, environment_authenticated earned): ALEPHIR_REFACTOR_002 F02.
    """
    if not receipt:
        return "missing-receipt"
    identity = str(receipt.get("compiler_identity") or "")
    if not identity.startswith(toolchain):
        return "wrong-toolchain"
    if receipt.get("truncation") is not False:
        return "truncated-export"
    if receipt.get("schema") != EXPORT_RECEIPT_SCHEMA:
        return "wrong-schema"
    if receipt.get("process_outcome") != "emitted":
        return "export-not-emitted"
    emitted = receipt.get("records_emitted")
    if type(emitted) is not int or emitted <= 0:
        return "empty-export"
    if module is not None:
        from .export_provenance import validate_receipt
        check = validate_receipt(receipt, module=module, artifact=artifact,
                                 proof_policy=proof_policy)
        if check.problems:
            return "invalid-provenance: " + check.problems[0]
    return None


def _intern(tree, nodes, memo):
    if not isinstance(tree, list) or not tree:
        tree = ["invalid"]
    tag = tree[0]
    if tag == "#":
        raise ProductionRefusal("corrupt-archive", "tree tag collides with a ref")
    child_pos = CHILD_POS.get(tag, ())
    parts = []
    child_ids = []
    for index, part in enumerate(tree):
        if index == 0:
            continue
        if index in child_pos:
            child = _intern(part, nodes, memo)
            child_ids.append(child)
            parts.append(("c", child))
        else:
            parts.append(("s", dumps(part)))
    key = (tag, tuple(parts))
    found = memo.get(key)
    if found is not None:
        return found
    node_id = len(nodes)
    memo[key] = node_id
    nodes.append({"tag": tag, "parts": parts, "child_ids": child_ids})
    return node_id


def _materialize(node_id, nodes, shared_index, stack):
    if node_id in stack:
        raise ProductionRefusal("corrupt-archive", "cycle")
    node = nodes[node_id]
    stack.add(node_id)
    out = [node["tag"]]
    for kind, value in node["parts"]:
        if kind == "s":
            out.append(json.loads(value))
        elif value in shared_index:
            out.append({"#": shared_index[value]})
        else:
            out.append(_materialize(value, nodes, shared_index, stack))
    stack.remove(node_id)
    return out


def _dag_archive(records):
    nodes = []
    memo = {}
    roots = []
    for row in records:
        type_id = _intern(row.get("type_tree"), nodes, memo)
        body = row.get("body_tree")
        body_id = None if body is None else _intern(body, nodes, memo)
        roots.append((type_id, body_id))
    counts = [0] * len(nodes)
    for type_id, body_id in roots:
        counts[type_id] += 1
        if body_id is not None:
            counts[body_id] += 1
    for node in nodes:
        for child in node["child_ids"]:
            counts[child] += 1
    shared = [False] * len(nodes)
    shared_index = {}

    def emit_cost(node_id):
        if node_id in shared_index:
            return len(dumps({"#": shared_index[node_id]}).encode("utf-8"))
        return len(dumps(_materialize(node_id, nodes, shared_index, set())).encode("utf-8"))

    for node_id, node in enumerate(nodes):
        if counts[node_id] < 2:
            continue
        entry = _materialize(node_id, nodes, shared_index, set())
        entry_bytes = len(dumps(entry).encode("utf-8"))
        ref_bytes = len(dumps({"#": len(shared_index)}).encode("utf-8"))
        # Children already shared stay shared. This node is not yet shared,
        # so emit_cost repeats its inline form once per reference.
        repeated = entry_bytes * counts[node_id]
        shared_cost = entry_bytes + ref_bytes * counts[node_id]
        if shared_cost < repeated:
            shared[node_id] = True
            shared_index[node_id] = len(shared_index)
    dictionary = [
        _materialize(node_id, nodes, {k: v for k, v in shared_index.items() if k != node_id}, set())
        for node_id in range(len(nodes)) if shared[node_id]
    ]
    # The comprehension above excludes the node from its own index, which
    # makes a self-reference inline. Rebuild with the finished index so a
    # child ref uses the stored dictionary position.
    dictionary = []
    for node_id in range(len(nodes)):
        if not shared[node_id]:
            continue
        dictionary.append(_materialize(
            node_id, nodes,
            {key: val for key, val in shared_index.items() if key != node_id},
            set()))
    declarations = []
    for row, (type_id, body_id) in zip(records, roots):
        decl = canon_record(row)
        decl.pop("type_tree")
        decl.pop("body_tree")
        decl["type"] = ({"#": shared_index[type_id]} if type_id in shared_index
                        else _materialize(type_id, nodes, shared_index, set()))
        if body_id is None:
            decl["body"] = None
        elif body_id in shared_index:
            decl["body"] = {"#": shared_index[body_id]}
        else:
            decl["body"] = _materialize(body_id, nodes, shared_index, set())
        declarations.append(decl)
    return {
        "encoding": "dag",
        "dictionary": dictionary,
        "declarations": declarations,
        "shared_nodes": len(dictionary),
        "literal_nodes": len(nodes) - len(dictionary),
    }


def _string_table(archive):
    strings = []
    index = {}

    def intern(text):
        if not isinstance(text, str) or len(text) < 8:
            return text
        if text not in index:
            index[text] = len(strings)
            strings.append(text)
        return {"s": index[text]}

    declarations = []
    for decl in archive["declarations"]:
        copy = dict(decl)
        for key in ("module", "source_file"):
            copy[key] = intern(copy.get(key))
        declarations.append(copy)
    if not strings:
        return None
    out = dict(archive)
    out["encoding"] = "dag"
    out["strings"] = strings
    out["declarations"] = declarations
    return out


def _envelope(body, records):
    return {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "format_version": FORMAT_VERSION,
        "authority_effect": "None",
        "toolchain": TOOLCHAIN,
        "exporter": EXPORTER,
        "erased_by_export": list(ERASED_BY_EXPORT),
        "not_archived_v2_fields": [f for f in V2_REQUIRED_FIELDS if f not in FIELDS],
        "declaration_count": len(records),
        **body,
    }


def _untree(node, dictionary, stack):
    if isinstance(node, dict):
        if set(node) != {"#"}:
            raise ProductionRefusal("corrupt-archive", "bad reference")
        index = node["#"]
        if not isinstance(index, int) or isinstance(index, bool):
            raise ProductionRefusal("corrupt-archive", "bad reference")
        if index < 0 or index >= len(dictionary):
            raise ProductionRefusal("missing-dictionary-entry", str(index))
        if index in stack:
            raise ProductionRefusal("corrupt-archive", "cycle")
        stack.add(index)
        built = _untree(dictionary[index], dictionary, stack)
        stack.remove(index)
        return built
    if isinstance(node, list):
        return [
            _untree(part, dictionary, stack) if isinstance(part, (list, dict)) else part
            for part in node
        ]
    return node


def _unstring(value, strings):
    if isinstance(value, dict) and set(value) == {"s"}:
        index = value["s"]
        if not isinstance(index, int) or index < 0 or index >= len(strings):
            raise ProductionRefusal("missing-dictionary-entry", "string")
        return strings[index]
    return value


def unpack_records(archive: dict) -> list:
    if archive.get("encoding") == "literal":
        return [canon_record(row) for row in archive.get("records") or []]
    if archive.get("encoding") != "dag":
        raise ProductionRefusal("corrupt-archive", "unknown encoding")
    dictionary = archive.get("dictionary")
    if not isinstance(dictionary, list):
        raise ProductionRefusal("corrupt-archive", "dictionary")
    strings = archive.get("strings") or []
    rows = []
    for decl in archive.get("declarations") or []:
        row = {}
        for key, value in decl.items():
            if key in ("type", "body"):
                continue
            row[key] = _unstring(value, strings)
        row["type_tree"] = _untree(decl.get("type"), dictionary, set())
        body = decl.get("body")
        row["body_tree"] = None if body is None else _untree(body, dictionary, set())
        rows.append(canon_record(row))
    return rows


def _round_trips(records, archive) -> bool:
    try:
        unpacked = unpack_records(archive)
    except ProductionRefusal:
        return False
    return [canon_record(row) for row in records] == unpacked


def pack_records(records: list) -> tuple:
    """Return the archive and a byte account. Sharing that costs more is dropped."""
    if not records:
        raise ProductionRefusal("empty-export")
    if any(is_demo_record(row) for row in records):
        raise ProductionRefusal("demo-receipt")
    raw = ("".join(dumps(canon_record(row)) + "\n" for row in records)).encode("utf-8")
    dag = _envelope(_dag_archive(records), records)
    if not _round_trips(records, dag):
        raise ProductionRefusal("reconstruction-failed", "dag")
    candidates = [("dag", dag)]
    strung = _string_table(dag)
    if strung is not None:
        strung = _envelope({k: v for k, v in strung.items()
                            if k not in ("schema", "normal_form", "format_version",
                                         "authority_effect", "toolchain", "exporter",
                                         "erased_by_export", "not_archived_v2_fields",
                                         "declaration_count")},
                           records)
        if _round_trips(records, strung):
            candidates.append(("dag-strings", strung))
    literal = _envelope({"encoding": "literal", "dictionary": [], "strings": [],
                         "declarations": [], "records": [canon_record(row) for row in records],
                         "shared_nodes": 0, "literal_nodes": 0}, records)
    if not _round_trips(records, literal):
        raise ProductionRefusal("reconstruction-failed", "literal")
    candidates.append(("literal", literal))
    encoded = [(name, item, dumps(item).encode("utf-8")) for name, item in candidates]
    name, archive, packed = min(encoded, key=lambda item: len(item[2]))
    account = {
        "raw_bytes": len(raw),
        "packed_bytes": len(packed),
        "net_bytes": len(packed) - len(raw),
        "raw_zlib_bytes": len(zlib.compress(raw, 9)),
        "packed_zlib_bytes": len(zlib.compress(packed, 9)),
        "encoding": name,
        "dictionary_bytes": len(dumps(archive.get("dictionary") or []).encode("utf-8")),
        "string_bytes": len(dumps(archive.get("strings") or []).encode("utf-8")),
        "shared_nodes": archive.get("shared_nodes") or 0,
        "literal_fallback": name == "literal",
        "positive_net_savings": len(packed) < len(raw),
    }
    if account["net_bytes"] > 0:
        sizes = {label: len(blob) for label, _item, blob in encoded}
        account["where_bytes_went"] = {
            "candidates": sizes,
            "dominant": max(sizes, key=sizes.get),
            "note": "envelope, dictionary, and unique proof bodies are charged",
        }
    return archive, account, packed


def verify_archive(archive_path, reference_path) -> dict:
    reasons = []
    try:
        archive = json.loads(Path(archive_path).read_text(encoding="utf-8"))
        reference = load_jsonl(Path(reference_path))
        unpacked = unpack_records(archive)
    except ProductionRefusal as exc:
        report = verification_report(
            byte_integrity=False, record_reconstruction=False,
            kernel_replay=False, mathematical_equivalence=False,
            independent_process=False, independent_implementation=False)
        return {"ok": False, "reasons": [exc.code], "detail": exc.detail,
                "full_verification": False, **report}
    except (OSError, json.JSONDecodeError) as exc:
        report = verification_report(
            byte_integrity=False, record_reconstruction=False,
            kernel_replay=False, mathematical_equivalence=False,
            independent_process=False, independent_implementation=False)
        return {"ok": False, "reasons": ["corrupt-archive"], "detail": str(exc),
                "full_verification": False, **report}
    left = [canon_record(row) for row in reference]
    right = [canon_record(row) for row in unpacked]
    reasons.extend(archive_contract_problems(archive))
    if len(left) != len(right):
        reasons.append("count-mismatch")
    mismatched = []
    for index, (src, dst) in enumerate(zip(left, right)):
        if src != dst:
            mismatched.append(src.get("name") or str(index))
    if mismatched:
        reasons.append("record-mismatch")
    reconstructed = "record-mismatch" not in reasons and "count-mismatch" not in reasons
    report = verification_report(
        byte_integrity=reconstructed and not reasons,
        record_reconstruction=reconstructed,
        kernel_replay=False,
        mathematical_equivalence=False,
        independent_process=False,
        independent_implementation=False,
    )
    return {
        "ok": not reasons,
        "reasons": reasons,
        "mismatched": mismatched[:20],
        "declarations": len(right),
        "reference_declarations": len(left),
        "full_verification": False,
        **report,
    }


def pages_cover_exhaustive(records, mode="all") -> dict:
    """Small pages over one real bucket must name the exhaustive pairs."""
    kinds = tuple(sorted({row.get("kind") or row.kind for row in records}))
    exhaustive = bucket_pairs(records, mode=mode, include_kinds=kinds)
    cursor = []
    paged = []
    pages = 0
    seen = set()
    while pages < 10000:
        page = bucket_pairs(
            records, mode=mode, include_kinds=kinds,
            max_pairs_per_bucket=1, resume_from=cursor)
        pages += 1
        fresh = []
        for pair in page["pairs"]:
            ident = (pair.left.name, pair.left.file, pair.right.name, pair.right.file)
            if ident in seen:
                continue
            seen.add(ident)
            fresh.append(ident)
            cursor.append(list(ident))
            paged.append(ident)
        if not page["incomplete_recall"] or not fresh:
            break
    full = sorted((pair.left.name, pair.right.name) for pair in exhaustive["pairs"])
    got = sorted((left, right) for left, _lf, right, _rf in paged)
    return {
        "ok": full == got and not exhaustive["incomplete_recall"],
        "exhaustive_pairs": len(full),
        "paged_pairs": len(got),
        "pages": pages,
        "incomplete_recall": bool(exhaustive["incomplete_recall"]),
        "retrieval": exhaustive["retrieval"],
    }


PREMISE_LEAN = """\
abbrev Weights := Nat → Nat

def total : List Nat → Weights → Nat
  | [], _ => 0
  | p :: ps, w => w p + total ps w

def sameAt (l : List Nat) (w v : Weights) (p : Nat) : Bool :=
  w p * total l v == v p * total l w

def sameProfile (l : List Nat) (w v : Weights) : Bool :=
  l.all (sameAt l w v)

def w0 : Weights := fun p => if p = 0 then 1 else 0
def v0 : Weights := fun _ => 0
def u0 : Weights := fun p => if p = 1 then 1 else 0

theorem zero_middle_breaks_trans :
    sameProfile [0, 1] w0 v0 = true ∧
    sameProfile [0, 1] v0 u0 = true ∧
    sameProfile [0, 1] w0 u0 = false ∧
    total [0, 1] v0 = 0 := by
  decide
"""
