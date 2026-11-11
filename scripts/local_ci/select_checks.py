#!/usr/bin/env python3
"""Select the checks a change actually reaches, and say why each one was selected.

Stdlib only. Reads the repository; runs nothing except `git`.

Selection rule (one rule, applied uniformly):
  A check is selected when its *watch set* meets the *reach* of the change.

  * reach(change)   = changed files, plus every Lean file that transitively imports a
                      changed Lean file (reverse import closure).
  * watch(check)    = the check file itself, files it names by repo path, script modules
                      it imports, and for every watched Lean file its forward import
                      closure (so a change to an imported theorem reaches the mutation
                      suite that compiles against it).
  * DAG nodes add an edge: a node whose lean_file / receipt_json / python_module is in
    reach selects the node's python_checks.

Anything changed that no check watches is reported as UNWATCHED, never silently passed.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(os.environ.get("OMEGA_ROOT") or Path(__file__).resolve().parents[2])

PATH_RE = re.compile(
    r"(?<![\w/.-])((?:lean4|scripts|docs|dag|code|tests|evidence|audit|atlas)/[\w./-]+?\.(?:lean|py|json|toml|rs))"
)
PY_IMPORT_RE = re.compile(r"^\s*(?:from\s+([\w.]+)\s+import|import\s+([\w.]+))", re.M)
LEAN_IMPORT_RE = re.compile(r"^\s*import\s+([\w.]+)", re.M)
LEAN_CALL_RE = re.compile(r"""[\[(,]\s*["'](?:lake|lean)["']""")
ALWAYS = ["scripts/validate_derivation_dag.py"]  # sub-second structural gate


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def read(rel: str) -> str:
    try:
        return (ROOT / rel).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


# ---------------------------------------------------------------- Lean import graph
def lean_graph() -> tuple[dict[str, set[str]], dict[str, str]]:
    """file -> imported files (repo-local only); module -> file."""
    files = [p.relative_to(ROOT).as_posix() for p in (ROOT / "lean4").rglob("*.lean")]
    mod_to_file = {f[len("lean4/"):-len(".lean")].replace("/", "."): f for f in files}
    imports = {f: {mod_to_file[m] for m in LEAN_IMPORT_RE.findall(read(f)) if m in mod_to_file} for f in files}
    return imports, mod_to_file


def closure(start: set[str], edges: dict[str, set[str]]) -> set[str]:
    seen, stack = set(start), list(start)
    while stack:
        for nxt in edges.get(stack.pop(), ()):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


# ---------------------------------------------------------------- checks and their watch sets
def py_local_imports(rel: str, text: str) -> set[str]:
    out = set()
    for a, b in PY_IMPORT_RE.findall(text):
        name = (a or b).split(".")
        for base in ("scripts", "code/python/src", "tests"):
            for k in range(len(name), 0, -1):
                cand = f"{base}/{'/'.join(name[:k])}"
                if (ROOT / f"{cand}.py").is_file():
                    out.add(f"{cand}.py")
                    break
                if (ROOT / cand / "__init__.py").is_file():
                    out.add(f"{cand}/__init__.py")
                    break
    return out


def discover_checks() -> dict[str, dict]:
    checks: dict[str, dict] = {}
    for p in sorted((ROOT / "tests").glob("test_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "unittest", "cmd": ["python3", "-m", "unittest", "-v", rel.replace("/", ".")[:-3]]}
    for p in sorted((ROOT / "scripts").glob("check_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "script", "cmd": ["python3", rel]}
    for p in sorted((ROOT / "code/python/tests").rglob("test_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "pytest", "cmd": ["python3", "-m", "pytest", "-q", rel]}
    for rel in ALWAYS + ["scripts/verify_genesis_record.py"]:
        checks.setdefault(rel, {"kind": "script", "cmd": ["python3", rel]})
    if (ROOT / "code/rust/Cargo.toml").is_file():
        checks["cargo:code/rust"] = {"kind": "cargo", "cmd": ["cargo", "test", "--manifest-path", "code/rust/Cargo.toml"],
                                     "watch_prefix": "code/rust/"}
    return checks


def watch_set(rel: str, info: dict, lean_imports: dict[str, set[str]]) -> set[str]:
    if info["kind"] == "cargo":
        return set()
    text = read(rel)
    named = set(PATH_RE.findall(text))
    w = {rel} | named | py_local_imports(rel, text)
    w |= closure({f for f in w if f.endswith(".lean")}, lean_imports)  # forward import closure
    # Needs the Lean toolchain only if it actually invokes lake/lean, not merely names .lean files.
    info["needs_lean"] = "OMEGA_TEST_LEAN_MUTATIONS" in text or bool(LEAN_CALL_RE.search(text))
    info["env"] = {"OMEGA_TEST_LEAN_MUTATIONS": "1"} if "OMEGA_TEST_LEAN_MUTATIONS" in text else {}
    return w


# ---------------------------------------------------------------- selection
def changed_files(base: str, worktree: bool) -> list[str]:
    out = set(git("diff", "--name-only", f"{base}...HEAD").split())
    if worktree:
        out |= set(git("diff", "--name-only", "HEAD").split())
        out |= set(git("ls-files", "--others", "--exclude-standard").split())
    return sorted(out)


def select(changed: list[str], run_all: bool = False) -> dict:
    lean_imports, _ = lean_graph()
    rev = defaultdict(set)
    for f, deps in lean_imports.items():
        for d in deps:
            rev[d].add(f)
    changed_set = set(changed)
    reach = closure({f for f in changed_set if f.endswith(".lean")}, rev) | changed_set

    checks = discover_checks()
    watches = {c: watch_set(c, i, lean_imports) for c, i in checks.items()}
    why: dict[str, list[str]] = defaultdict(list)
    watched_any: set[str] = set()

    for c, info in checks.items():
        if run_all:
            why[c].append("-All")
            continue
        if c in ALWAYS:
            why[c].append("always (structural DAG gate)")
        if info["kind"] == "cargo":
            hit = sorted(f for f in changed_set if f.startswith(info["watch_prefix"]))
        else:
            hit = sorted(watches[c] & reach)
        watched_any |= set(hit) & changed_set
        for f in hit[:3]:
            src = f if f in changed_set else f"{f} (imports a changed Lean file)"
            why[c].append(f"watches {src}")
        if len(hit) > 3:
            why[c].append(f"... and {len(hit) - 3} more watched files")

    dag = json.loads(read("dag/derivation_dag.json") or "{}")
    for node in dag.get("nodes", []):
        a = node.get("artifacts", {})
        touched = [x for x in (a.get("lean_file"), a.get("receipt_json"), node.get("python_module")) if x and x in reach]
        if not touched or run_all:
            continue
        watched_any |= set(touched) & changed_set
        for chk in a.get("python_checks", []):
            if chk in checks:
                why[chk].append(f"DAG {node['id']} -> {touched[0]}")

    lean_targets = sorted({f[len('lean4/'):-len('.lean')].replace('/', '.') for f in reach if f.endswith('.lean')})
    plan = []
    for c in sorted(why):
        info = checks[c]
        plan.append({"check": c, "kind": info["kind"], "cmd": info["cmd"], "env": info.get("env", {}),
                     "toolchain": "rust" if info["kind"] == "cargo" else ("lean" if info.get("needs_lean") else "python"),
                     "why": sorted(set(why[c]))})
    lake_inputs = {"lakefile.toml", "lean-toolchain", "lake-manifest.json"} & changed_set
    if lean_targets or lake_inputs or any(p["toolchain"] == "lean" for p in plan):
        # Incremental: the .lake cache volume keeps untouched modules compiled.
        reasons = [f"rebuild {len(lean_targets)} changed/dependent modules"] if lean_targets else []
        reasons += [f"watches {f}" for f in sorted(lake_inputs)]
        reasons += [] if reasons else ["selected Lean checks need compiled modules"]
        plan.insert(0, {"check": "lake:build", "kind": "lake", "cmd": ["lake", "build"], "env": {},
                        "toolchain": "lean", "why": reasons})
        watched_any |= lake_inputs
    unwatched = sorted(f for f in changed_set - watched_any if not f.endswith((".md", ".txt", ".pdf")))
    return {"changed": changed, "lean_build_targets": lean_targets, "plan": plan,
            "unwatched_code_or_data": unwatched,
            "unwatched_prose": sorted(f for f in changed_set - watched_any if f.endswith((".md", ".txt", ".pdf")))}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--worktree", action="store_true", help="include uncommitted and untracked files")
    ap.add_argument("--files", nargs="*", help="explicit changed files instead of a git diff")
    ap.add_argument("--all", action="store_true", help="select every check")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    changed = [] if a.all else (a.files if a.files is not None else changed_files(a.base, a.worktree))
    res = select(changed, a.all)
    if a.json:
        print(json.dumps(res, indent=1))
        return 0
    print(f"{len(changed)} changed files -> {len(res['plan'])} checks, {len(res['lean_build_targets'])} Lean modules to build")
    by_tc = defaultdict(int)
    for p in res["plan"]:
        by_tc[p["toolchain"]] += 1
    print("  by toolchain:", dict(by_tc))
    for p in res["plan"]:
        print(f"  [{p['toolchain']:6}] {p['check']}")
        for w in p["why"][:4]:
            print(f"           because {w}")
    if res["unwatched_code_or_data"]:
        print("UNWATCHED (changed, but no check looks at it):")
        for f in res["unwatched_code_or_data"]:
            print("   ", f)
    return 0


if __name__ == "__main__":
    sys.exit(main())
