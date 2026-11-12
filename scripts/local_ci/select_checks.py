#!/usr/bin/env python3
"""Select the checks a change reaches, and say why each one was selected.

Stdlib only. Reads the repository and runs nothing except `git`.

Selection rule (one rule, applied uniformly):
  A check is selected when its *watch set* meets the *reach* of the change.

  * reach(change)  = the changed files, plus every Lean file that transitively imports a
                     changed Lean file (reverse import closure).
  * watch(check)   = the transitive closure, from the check file, of
                       - Python imports: absolute, relative (`from . import x`), package
                         `__init__` chains, and submodules named in `from pkg import mod`;
                       - file paths the code names as string literals or `ROOT / "a" / "b.py"`
                         chains, including module-level names bound to such paths. This is how
                         `importlib`, `runpy` and `subprocess` targets are found. A named
                         directory watches everything under it;
                       - Lean imports of every watched Lean file (every import form that
                         scripts/check_primitive_difference.py reads);
                       - entries declared in scripts/local_ci/declared_deps.json, for
                         dependencies no static reading can recover.
  * DAG edge: a node whose lean_file / receipt_json / python_module is in reach selects the
    node's python_checks.

A changed code or data file that no check watches is UNWATCHED and makes the plan
incomplete. It is never counted as passing.
"""
from __future__ import annotations

import argparse
import ast
import json
import os
import re
import subprocess
import sys
import warnings
from collections import defaultdict
from fnmatch import fnmatchcase
from pathlib import Path

ROOT = Path(os.environ.get("OMEGA_ROOT") or Path(__file__).resolve().parents[2])

REPO_DIRS = ("lean4", "scripts", "docs", "dag", "code", "tests", "evidence", "audit", "atlas",
             "research", "education", "ci")
PROSE_SUFFIXES = (".md", ".txt", ".pdf", ".tex", ".bib", ".png", ".jpg", ".svg", ".html")
PY_ROOTS = ("scripts", "code/python/src", "code/python", "tests")
BASE_DIRS = {*REPO_DIRS, *PY_ROOTS, "code/python/tests", "code/rust"}
LEAN_CALL_RE = re.compile(r"""[\[(,]\s*["'](?:lake|lean)["']""")
LEAN_ENV_MARKERS = ("OMEGA_TEST_LEAN_MUTATIONS", "OMEGA_REQUIRE_LEAN_ARTIFACTS")
ALWAYS = ["scripts/validate_derivation_dag.py"]  # sub-second structural gate
LAKE_INPUTS = {"lakefile.toml", "lean-toolchain", "lake-manifest.json"}


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def read(rel: str) -> str:
    try:
        return (ROOT / rel).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def is_file(rel: str) -> bool:
    return (ROOT / rel).is_file()


# ---------------------------------------------------------------- Lean import graph
def _lean_import_reader():
    """The established reader of Lean import commands (public/meta/all forms included)."""
    sys.path.insert(0, str(ROOT / "scripts"))
    try:
        import check_primitive_difference as cpd  # noqa: PLC0415
        return cpd.lean_imported_modules
    except Exception:  # noqa: BLE001 - fall back to the same grammar, inlined
        imp = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([^\n]*)", re.M)

        def read_imports(text: str) -> list[str]:
            return [n for rest in imp.findall(text) for n in rest.split("--", 1)[0].split()
                    if re.fullmatch(r"[A-Za-z_][\w.']*", n) and n != "all"]
        return read_imports
    finally:
        sys.path.pop(0)


def lean_graph() -> dict[str, set[str]]:
    """Lean file -> repository Lean files it imports."""
    reader = _lean_import_reader()
    files = [p.relative_to(ROOT).as_posix() for p in (ROOT / "lean4").rglob("*.lean")]
    mod_to_file = {f[len("lean4/"):-len(".lean")].replace("/", "."): f for f in files}
    return {f: {mod_to_file[m] for m in reader(read(f)) if m in mod_to_file} for f in files}


def closure(start: set[str], edges) -> set[str]:
    seen, stack = set(start), list(start)
    while stack:
        for nxt in edges(stack.pop()):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


# ---------------------------------------------------------------- Python and path dependencies
def _norm(path: str) -> str | None:
    p = path.replace("\\", "/").strip().lstrip("./")
    while "//" in p:
        p = p.replace("//", "/")
    if not p or p.split("/", 1)[0] not in REPO_DIRS and p not in LAKE_INPUTS:
        return None
    return p.rstrip("/")


def _path_chain(node: ast.AST, names: dict[str, str]) -> str | None:
    """'a/b' for  ROOT / "a" / "b",  NAME / "b" (NAME bound to a path), or a bare literal."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.Name):
        return names.get(node.id)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        left, right = _path_chain(node.left, names), _path_chain(node.right, names)
        if right is None:
            return None
        return f"{left}/{right}" if left else right
    if isinstance(node, ast.Call) and getattr(node.func, "attr", "") == "joinpath":
        base = _path_chain(node.func.value, names)
        parts = [_path_chain(a, names) for a in node.args]
        if all(parts):
            return "/".join([base, *parts] if base else parts)
    return None


def _module_candidates(dotted: str, here: str) -> list[str]:
    parts = dotted.split(".")
    bases = [Path(here).parent.as_posix(), *PY_ROOTS]
    out = []
    for base in bases:
        stem = f"{base}/{'/'.join(parts)}" if base not in ("", ".") else "/".join(parts)
        for cand in (f"{stem}.py", f"{stem}/__init__.py"):
            if is_file(cand):
                out.append(cand)
                # Importing a.b.c also executes a/__init__.py and a/b/__init__.py.
                for k in range(1, len(parts)):
                    pkg = f"{base}/{'/'.join(parts[:k])}/__init__.py" if base not in ("", ".") else \
                        f"{'/'.join(parts[:k])}/__init__.py"
                    if is_file(pkg):
                        out.append(pkg)
                return out
    return out


def py_dependencies(rel: str) -> set[str]:
    """Repository files a Python file depends on, by static reading (one step)."""
    text = read(rel)
    deps: set[str] = set()
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            tree = ast.parse(text)
    except SyntaxError:
        tree = None
    if tree is None:
        return {p for p in (_norm(m) for m in re.findall(r"[\w./-]+", text)) if p and (ROOT / p).exists()}

    names: dict[str, str] = {}
    for stmt in tree.body:  # module-level NAME = <path chain>
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            chain = _path_chain(stmt.value, names)
            if chain:
                names[stmt.targets[0].id] = chain

    pkg_dir = Path(rel).parent
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                deps.update(_module_candidates(alias.name, rel))
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = pkg_dir
                for _ in range(node.level - 1):
                    base = base.parent
                prefix = base.as_posix()
                mod = node.module.replace(".", "/") if node.module else ""
                targets = [f"{prefix}/{mod}".rstrip("/")] if mod else []
                targets += [f"{prefix}/{(mod + '/') if mod else ''}{a.name}" for a in node.names]
                for t in targets:
                    for cand in (f"{t}.py", f"{t}/__init__.py"):
                        if is_file(cand):
                            deps.add(cand)
                if is_file(f"{prefix}/__init__.py"):
                    deps.add(f"{prefix}/__init__.py")
            elif node.module:
                deps.update(_module_candidates(node.module, rel))
                for a in node.names:  # from pkg import submodule
                    deps.update(_module_candidates(f"{node.module}.{a.name}", rel))
        if isinstance(node, (ast.Constant, ast.BinOp, ast.Call)):
            chain = _path_chain(node, names)
            if chain and (p := _norm(chain)) and (ROOT / p).exists():
                if (ROOT / p).is_dir():
                    # A top-level or import-root directory is a base for building paths,
                    # not a dependency on everything beneath it.
                    if p not in BASE_DIRS:
                        deps.add(p + "/")
                else:
                    deps.add(p)
    deps.discard(rel)
    return deps


def declared_deps() -> dict[str, list[str]]:
    data = json.loads(read("scripts/local_ci/declared_deps.json") or "{}")
    return {k: v for k, v in data.items() if not k.startswith("_")}


class Watch:
    """Watched files plus watched directory prefixes for one check."""

    def __init__(self) -> None:
        self.files: set[str] = set()
        self.dirs: set[str] = set()

    def meets(self, reach: set[str]) -> list[str]:
        return sorted(f for f in reach if f in self.files or any(f.startswith(d) for d in self.dirs))


def watch_set(rel: str, lean_imports: dict[str, set[str]], declared: dict[str, list[str]],
              py_cache: dict[str, set[str]]) -> Watch:
    w = Watch()

    def edges(f: str) -> set[str]:
        if f.endswith("/"):
            return set()
        if f.endswith(".lean"):
            return lean_imports.get(f, set())
        if f.endswith(".py"):
            if f not in py_cache:
                py_cache[f] = py_dependencies(f)
            return py_cache[f]
        return set()

    start = {rel, *declared.get(rel, [])}
    for f in closure(start, edges):
        (w.dirs if f.endswith("/") else w.files).add(f)
    return w


def lean_usage(text: str) -> tuple[set[str], bool]:
    """(environment keys the code reads, whether it launches lake/lean), from code, not strings.

    A marker that only appears inside a string literal (for example fixture source written by a
    test) does not count; a real `os.environ.get("KEY")`, `environ["KEY"]` or `["lake", ...]` does.
    """
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            tree = ast.parse(text)
    except SyntaxError:
        return {m for m in LEAN_ENV_MARKERS if m in text}, bool(LEAN_CALL_RE.search(text))
    keys: set[str] = set()
    calls = False
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and getattr(node.func, "attr", "") in ("get", "getenv", "setdefault", "pop"):
            if node.args and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                keys.add(node.args[0].value)
        elif isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, str):
            keys.add(node.slice.value)
        elif isinstance(node, (ast.List, ast.Tuple)) and node.elts:
            first = node.elts[0]
            if isinstance(first, ast.Constant) and first.value in ("lake", "lean"):
                calls = True
    return keys, calls


# ---------------------------------------------------------------- checks
def discover_checks() -> dict[str, dict]:
    checks: dict[str, dict] = {}
    for p in sorted((ROOT / "tests").glob("test_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "unittest", "cmd": ["python3", "-m", "unittest", "discover", "-s", "tests", "-p", p.name, "-v"]}
    for p in sorted((ROOT / "scripts").glob("check_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "script", "cmd": ["python3", rel]}
    for p in sorted((ROOT / "code/python/tests").rglob("test_*.py")):
        rel = p.relative_to(ROOT).as_posix()
        checks[rel] = {"kind": "pytest", "cmd": ["python3", "-m", "pytest", "-q", "-rs", rel]}
    for rel in ALWAYS + ["scripts/verify_genesis_record.py"]:
        checks.setdefault(rel, {"kind": "script", "cmd": ["python3", rel]})
    if is_file("code/rust/Cargo.toml"):
        # Same two passes as the hosted workflow.
        for profile, extra in (("debug", []), ("release", ["--release"])):
            checks[f"cargo:code/rust:{profile}"] = {
                "kind": "cargo", "cmd": ["cargo", "test", *extra, "--manifest-path", "code/rust/Cargo.toml"],
                "watch_prefix": "code/rust/"}
    for info in checks.values():
        info["env"] = {}
    for rel, info in checks.items():
        if info["kind"] == "cargo":
            continue
        env_keys, calls_lean = lean_usage(read(rel))
        info["needs_lean"] = bool(env_keys & set(LEAN_ENV_MARKERS)) or calls_lean
        if "OMEGA_TEST_LEAN_MUTATIONS" in env_keys:
            info["env"]["OMEGA_TEST_LEAN_MUTATIONS"] = "1"
    return checks


# ---------------------------------------------------------------- selection
def changed_files(base: str, head: str = "HEAD", worktree: bool = False) -> list[str]:
    out = set(git("diff", "--name-only", "-z", f"{base}...{head}").split("\0"))
    if worktree:
        out.update(git("diff", "--name-only", "-z", "HEAD").split("\0"))
        out.update(git("ls-files", "--others", "--exclude-standard", "-z").split("\0"))
    return sorted(out - {""})


def select(changed: list[str], run_all: bool = False, waive: list[str] | None = None) -> dict:
    lean_imports = lean_graph()
    rev: dict[str, set[str]] = defaultdict(set)
    for f, deps in lean_imports.items():
        for d in deps:
            rev[d].add(f)
    changed_set = set(changed)
    reach = closure({f for f in changed_set if f in lean_imports}, lambda f: rev.get(f, set())) | changed_set

    checks = discover_checks()
    declared = declared_deps()
    py_cache: dict[str, set[str]] = {}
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
            hit = watch_set(c, lean_imports, declared, py_cache).meets(reach)
        watched_any |= set(hit) & changed_set
        for f in hit[:3]:
            why[c].append(f"watches {f}" if f in changed_set else f"watches {f} (imports a changed Lean file)")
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

    lean_targets = sorted({f[len('lean4/'):-len('.lean')].replace('/', '.') for f in reach if f in lean_imports})
    plan = []
    for c in sorted(why):
        info = checks[c]
        plan.append({"check": c, "kind": info["kind"], "cmd": info["cmd"], "env": info["env"],
                     "toolchain": "rust" if info["kind"] == "cargo" else ("lean" if info.get("needs_lean") else "python"),
                     "why": sorted(set(why[c]))})

    lake_inputs = LAKE_INPUTS & changed_set
    if run_all or lean_targets or lake_inputs or any(p["toolchain"] == "lean" for p in plan):
        # Incremental: the .lake cache volume keeps untouched modules compiled.
        reasons = [f"rebuild {len(lean_targets)} changed/dependent modules"] if lean_targets else []
        reasons += [f"watches {f}" for f in sorted(lake_inputs)]
        reasons += [] if reasons else ["selected Lean checks need compiled modules"]
        plan.insert(0, {"check": "lake:build", "kind": "lake", "cmd": ["lake", "build"], "env": {},
                        "toolchain": "lean", "why": reasons})
        watched_any |= lake_inputs

    unwatched_all = changed_set - watched_any
    prose = sorted(f for f in unwatched_all if f.lower().endswith(PROSE_SUFFIXES))
    code = sorted(f for f in unwatched_all if not f.lower().endswith(PROSE_SUFFIXES))
    waive = waive or []
    waived = [f for f in code if any(fnmatchcase(f, glob) for glob in waive)]
    blocking = [f for f in code if f not in waived]
    return {"changed": sorted(changed_set), "lean_build_targets": lean_targets, "plan": plan,
            "unwatched_code_or_data": blocking, "waived": waived, "unwatched_prose": prose,
            "complete": not blocking}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--worktree", action="store_true", help="include uncommitted and untracked files")
    ap.add_argument("--files", nargs="*", help="explicit changed files instead of a git diff")
    ap.add_argument("--all", action="store_true", help="select every check")
    ap.add_argument("--waive", nargs="*", default=[], help="paths or globs accepted as unwatched")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    changed = [] if a.all else (a.files if a.files is not None else changed_files(a.base, worktree=a.worktree))
    res = select(changed, a.all, a.waive)
    if a.json:
        print(json.dumps(res, indent=1))
        return 0
    print(f"{len(res['changed'])} changed files -> {len(res['plan'])} checks, "
          f"{len(res['lean_build_targets'])} Lean modules reached")
    for p in res["plan"]:
        print(f"  [{p['toolchain']:6}] {p['check']}")
        for w in p["why"][:4]:
            print(f"           because {w}")
    for f in res["unwatched_code_or_data"]:
        print(f"UNWATCHED {f}")
    for f in res["waived"]:
        print(f"WAIVED    {f}")
    print("plan complete" if res["complete"] else "plan INCOMPLETE: unwatched changes above")
    return 0


if __name__ == "__main__":
    sys.exit(main())
