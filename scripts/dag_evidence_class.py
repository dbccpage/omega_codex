"""Constrained schema for the optional `evidence_class` field of derivation DAG nodes.

The field says what the passing facets of a DERIVED node establish together. A node may not
promote itself by metadata alone: each class has witness conditions checked against the
node's artifacts and its Lean receipt, and a node that declares a class it does not meet is
refused.

Classes:
- FORMALLY_CORRESPONDENT: the node's claim is the Lean statement itself. Witnesses: a Lean
  file, module and verified receipt for that file whose recorded source hash and direct-import
  hashes match the files on disk now; every listed theorem is in the receipt's dependency
  census; and no computational check, since a claim that rests on a Python computation is not
  the Lean statement.
- LEAN_ANCHORED_COMPUTATIONAL_CHECK: a Lean anchor holds the exact algebra a Python check
  relies on; the Python implementation is not shown correct in Lean. Witnesses: the same Lean
  receipt conditions, and at least one standalone computational check that exists on disk.

Check roles. Every entry of `python_checks` is a computational check of the node's claim unless
its role is declared in CHECK_ROLES as something else (a DAG-wide meta check, or a Lean mutation
test, which checks that the Lean statements are not vacuous rather than computing the claim).
The default is computational wherever the file lives (scripts/, tests/, audit/, ...), so moving
a computation out of scripts/ cannot promote a node.

Execution binding. A computational check listed on a node is only REGISTERED. For a
LEAN_ANCHORED_COMPUTATIONAL_CHECK node the audit generator calls execute_computational_checks,
which runs each check on the current bytes and records EXECUTED_AND_BOUND with the SHA-256 of
the check and of the local modules it imports, taken before and after the run (a change during
the run, or a non-zero exit, refuses). execution_binding_problems compares a recorded binding
with the bytes on disk, so an audit whose checks have since changed is detectably stale.

What a pass does not show: that the Lean statement says what the node's prose says. Matching
prose to a statement is a reading, not a check this module can make.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

FORMALLY_CORRESPONDENT = "FORMALLY_CORRESPONDENT"
LEAN_ANCHORED_COMPUTATIONAL_CHECK = "LEAN_ANCHORED_COMPUTATIONAL_CHECK"
ALLOWED = (FORMALLY_CORRESPONDENT, LEAN_ANCHORED_COMPUTATIONAL_CHECK)
COMPUTATIONAL = "computational"
DAG_META = "dag_meta"
LEAN_MUTATION = "lean_mutation"
# Declared roles of the checks that are not a computation of a node's claim. Anything not listed
# here is COMPUTATIONAL (fail closed).
CHECK_ROLES = {
    "scripts/check_primitive_difference.py": DAG_META,
    "tests/test_ftc_lean_mutations.py": LEAN_MUTATION,
}
META_CHECKS = frozenset(c for c, r in CHECK_ROLES.items() if r == DAG_META)


def check_role(path: Any) -> str:
    return CHECK_ROLES.get(path, COMPUTATIONAL) if isinstance(path, str) else COMPUTATIONAL


def computational_checks(node: dict[str, Any]) -> list[str]:
    checks = node.get("artifacts", {}).get("python_checks", []) or []
    return [c if isinstance(c, str) else repr(c) for c in checks if check_role(c) == COMPUTATIONAL]


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evidence_class_problems(node: dict[str, Any], root: Path) -> list[str]:
    """Return the reasons the node's declared evidence_class is not witnessed (empty if it is)."""
    if "evidence_class" not in node:
        return []
    cls = node["evidence_class"]
    nid = node.get("id", "?")
    if cls not in ALLOWED:
        return [f"{nid}: evidence_class {cls!r} is not one of {list(ALLOWED)}"]
    problems: list[str] = []
    if node.get("bucket") != "DERIVED":
        problems.append(f"{nid}: evidence_class is only for DERIVED nodes, not {node.get('bucket')!r}")
    art = node.get("artifacts", {}) or {}
    lean_file, module, receipt_rel = art.get("lean_file"), art.get("lean_module"), art.get("receipt_json")
    theorems = art.get("lean_theorems") or []
    if not (lean_file and module and receipt_rel):
        problems.append(f"{nid}: {cls} needs lean_file, lean_module and receipt_json")
    elif not theorems:
        problems.append(f"{nid}: {cls} needs at least one Lean theorem")
    else:
        if not (root / lean_file).is_file():
            problems.append(f"{nid}: Lean file {lean_file} does not exist")
        receipt_path = root / receipt_rel
        if not receipt_path.is_file():
            problems.append(f"{nid}: receipt {receipt_rel} does not exist")
        else:
            try:
                receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
            except ValueError as exc:
                return problems + [f"{nid}: receipt {receipt_rel} is not JSON ({exc})"]
            if receipt.get("verified") is not True:
                problems.append(f"{nid}: receipt {receipt_rel} is not verified")
            if receipt.get("source") != lean_file:
                problems.append(f"{nid}: receipt {receipt_rel} is for {receipt.get('source')!r}, not {lean_file}")
            elif (root / lean_file).is_file() and receipt.get("source_sha256") != _sha256(root / lean_file):
                problems.append(f"{nid}: receipt {receipt_rel} source_sha256 does not match {lean_file} on disk (stale receipt)")
            imports = receipt.get("direct_imports", {})
            if not isinstance(imports, dict):
                problems.append(f"{nid}: receipt {receipt_rel} direct_imports is not an object")
            else:
                for imp_rel, imp_sha in imports.items():
                    imp_path = root / imp_rel
                    if not imp_path.is_file() or _sha256(imp_path) != imp_sha:
                        problems.append(f"{nid}: receipt {receipt_rel} direct import {imp_rel} is missing or changed")
            deps = receipt.get("dependencies")
            if not isinstance(deps, dict):
                problems.append(f"{nid}: receipt {receipt_rel} has no dependency census")
            else:
                missing = [t for t in theorems if t not in deps]
                if missing:
                    problems.append(f"{nid}: theorems not in the receipt census: {missing}")
    comp = computational_checks(node)
    if cls == FORMALLY_CORRESPONDENT and comp:
        problems.append(f"{nid}: FORMALLY_CORRESPONDENT but the claim rests on computational checks {comp}")
    if cls == LEAN_ANCHORED_COMPUTATIONAL_CHECK:
        if not comp:
            problems.append(f"{nid}: LEAN_ANCHORED_COMPUTATIONAL_CHECK needs a computational check script")
        for c in comp:
            if not (root / c).is_file():
                problems.append(f"{nid}: computational check {c} does not exist")
    return problems


def validated_evidence_class(node: dict[str, Any], root: Path) -> str | None:
    """The node's evidence_class if witnessed, None if absent; raises ValueError otherwise."""
    problems = evidence_class_problems(node, root)
    if problems:
        raise ValueError("; ".join(problems))
    return node.get("evidence_class")


REGISTERED = "COMPUTATIONAL_CHECK_REGISTERED"
EXECUTED_AND_BOUND = "COMPUTATIONAL_CHECK_EXECUTED_AND_BOUND"
_IMPORT_RE = re.compile(r"^\s*(?:import\s+(\w+)|from\s+(\w+)\s+import)|\bload\(\s*[\"'](\w+)[\"']\s*\)", re.M)


def local_imports(check: str, root: Path) -> list[str]:
    """scripts/ modules a check imports (directly, or one level through scripts/ helpers)."""
    seen: list[str] = []
    todo = [check]
    while todo:
        text = (root / todo.pop()).read_text(encoding="utf-8")
        for m in _IMPORT_RE.finditer(text):
            name = next(g for g in m.groups() if g)
            rel = f"scripts/{name}.py"
            if rel != check and rel not in seen and (root / rel).is_file():
                seen.append(rel)
                todo.append(rel)
    return sorted(seen)


def _bound_hashes(check: str, root: Path) -> dict[str, str]:
    return {rel: _sha256(root / rel) for rel in [check, *local_imports(check, root)]}


def execute_computational_checks(node: dict[str, Any], root: Path, cache: dict | None = None) -> list[dict[str, Any]]:
    """Run each computational check of the node on the current bytes; raise ValueError on failure."""
    records = []
    for check in computational_checks(node):
        if cache is not None and check in cache:
            records.append(cache[check])
            continue
        path = root / check
        if not path.is_file():
            raise ValueError(f"{node.get('id', '?')}: computational check {check} does not exist")
        before = _bound_hashes(check, root)
        env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
        proc = subprocess.run([sys.executable, str(path)], cwd=root, env=env, capture_output=True,
                              text=True, check=False, timeout=900)
        after = _bound_hashes(check, root)
        if proc.returncode != 0:
            raise ValueError(f"{node.get('id', '?')}: computational check {check} failed "
                             f"(exit {proc.returncode}):\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}")
        if before != after:
            raise ValueError(f"{node.get('id', '?')}: {check} or its imports changed during execution")
        rec = {"check": check, "status": EXECUTED_AND_BOUND, "exit_code": 0,
               "sha256": before[check], "local_imports": {k: v for k, v in before.items() if k != check}}
        if cache is not None:
            cache[check] = rec
        records.append(rec)
    return records


def execution_binding_problems(records: list[dict[str, Any]], root: Path) -> list[str]:
    """Reasons a recorded execution binding no longer matches the bytes on disk (empty if it does)."""
    problems = []
    for rec in records:
        check = rec.get("check")
        if rec.get("status") != EXECUTED_AND_BOUND or not isinstance(check, str):
            problems.append(f"{check!r}: not an executed binding")
            continue
        if not (root / check).is_file():
            problems.append(f"{check}: no longer exists")
            continue
        recorded = {check: rec.get("sha256"), **(rec.get("local_imports") or {})}
        current = _bound_hashes(check, root)
        if recorded != current:
            changed = sorted(k for k in set(recorded) | set(current) if recorded.get(k) != current.get(k))
            problems.append(f"{check}: changed since it was executed ({changed})")
    return problems
