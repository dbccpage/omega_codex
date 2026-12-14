#!/usr/bin/env python3
"""impacted_crates.py -- changed paths -> the crates that must be re-checked.

PKT-20260722-M2-EPOCH8 (EPOCH-008 / P1-7-S2).

WHY THIS EXISTS
---------------
`cargo check -j 1 --workspace` was REMOVED from pre-push on 2026-07-21 by
operator ruling: a cold whole-workspace check costs many minutes, `jobs = 1` is
pinned to dodge LLVM OOM, and every push paid it -- including docs-only pushes.
The standing cost pushed people toward `--no-verify`, which also disables the
contract and packet gates. **That ruling was correct and is not re-litigated
here.** The consequence, though, is that nothing compiles the tree on any
trigger. The resolution is impacted-crate SELECTION, not reinstatement.

Given a set of changed paths, this script answers one question: which workspace
members could this change possibly break? That is the changed members plus their
reverse-dependency closure -- everything that depends on them, transitively.

Three consumers need this exact answer (the pre-push hook, the conductor's rust
lane, and any future CI leg). Writing it three times guarantees three different
reverse-dependency semantics, so it lives here once.

WHAT IT DOES NOT DO
-------------------
It selects. It does not compile, and it never invokes git mutations. Whether
pre-push BLOCKS on the selection is an operator decision (the 2026-07-21 ruling
is operator doctrine) -- see `.githooks/pre-push` and OMEGA_IMPACTED_GATE.

USAGE
-----
    python scripts/impacted_crates.py --changed-from origin/main
    python scripts/impacted_crates.py --paths omega_engine/crates/omega_types/src/authority.rs
    python scripts/impacted_crates.py --changed-from origin/main --cargo-args
    python scripts/impacted_crates.py --test

Exit 0 always on success (an empty selection is a valid, common answer).
Exit 2 on a usage or environment error.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
WORKSPACE_MANIFEST = REPO_ROOT / "omega_engine" / "crates_rs" / "Cargo.toml"

# Every workspace member lives under this prefix (repo-relative, POSIX form).
# A change touching nothing under it cannot impact any crate, which lets the
# docs-only path short-circuit BEFORE paying for `cargo metadata`.
WORKSPACE_PREFIX = "omega_engine/"

# Paths that invalidate the whole workspace regardless of member boundaries:
# build configuration the entire graph is compiled under.
GLOBAL_INVALIDATORS = (
    ".cargo/config.toml",
    "omega_engine/Cargo.toml",
    "omega_engine/Cargo.lock",
    "omega_engine/crates_rs/Cargo.toml",
    "omega_engine/crates_rs/Cargo.lock",
    "rust-toolchain",
    "rust-toolchain.toml",
)


def _run(cmd: list[str]) -> str:
    try:
        proc = subprocess.run(
            cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False
        )
    except FileNotFoundError as exc:
        raise SystemExit(f"impacted_crates: {cmd[0]} not found: {exc}") from exc
    if proc.returncode != 0:
        raise SystemExit(
            f"impacted_crates: {' '.join(cmd)} failed ({proc.returncode}):\n{proc.stderr}"
        )
    return proc.stdout


def normalize(path: str) -> str:
    """Repo-relative, forward-slashed, no leading './'."""
    return path.replace("\\", "/").lstrip("./") if path.startswith("./") else path.replace("\\", "/")


def changed_paths_from_git(ref: str) -> list[str]:
    """Files differing between `ref` and the working tree."""
    out = _run(["git", "diff", "--name-only", f"{ref}...HEAD"])
    staged = _run(["git", "diff", "--name-only", "--cached"])
    unstaged = _run(["git", "diff", "--name-only"])
    seen = []
    for blob in (out, staged, unstaged):
        for line in blob.splitlines():
            line = normalize(line.strip())
            if line and line not in seen:
                seen.append(line)
    return seen


def load_workspace() -> tuple[dict[str, str], dict[str, set[str]]]:
    """Return (package name -> repo-relative dir, package name -> its deps).

    Only workspace members appear; external crates are filtered out of the
    dependency sets so the closure stays inside the workspace.
    """
    raw = _run(
        [
            "cargo",
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
            str(WORKSPACE_MANIFEST),
        ]
    )
    meta = json.loads(raw)
    dirs: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    for pkg in meta.get("packages", []):
        name = pkg["name"]
        pkg_dir = Path(pkg["manifest_path"]).resolve().parent
        try:
            rel = pkg_dir.relative_to(REPO_ROOT).as_posix()
        except ValueError:
            # A path dependency outside the repo; not selectable.
            continue
        dirs[name] = rel
        deps[name] = {d["name"] for d in pkg.get("dependencies", [])}

    members = set(dirs)
    for name in deps:
        deps[name] &= members
    return dirs, deps


# A path only belongs to a package if it is one of that package's own compile
# inputs. Nesting alone is not enough -- see `owning_package`.
COMPILE_INPUT_DIRS = ("src/", "tests/", "benches/", "examples/", "build/")
COMPILE_INPUT_FILES = ("Cargo.toml", "build.rs")


def owning_package(path: str, dirs: dict[str, str]) -> str | None:
    """The workspace member owning `path`, or None.

    TWO rules, and the second is the one that matters:

    1. Longest matching package directory wins. The root package `omega_core`
       lives at `omega_engine/`, and every crate is nested beneath it, so
       without longest-match every file in the tree would select the root.

    2. The path must be one of that package's OWN compile inputs -- under its
       `src/`, `tests/`, `benches/`, `examples/`, or its `Cargo.toml`/`build.rs`.
       Nesting alone is not enough. Without this,
       `omega_engine/products/anomalon_ai/web/app/page.tsx` selects `omega_core`
       (nothing else matches, so the root package swallows it) and a TypeScript
       edit drags 40+ crates into the gate -- which is exactly the path-filter
       defect in `rust-ci.yml:7`, reproduced in a new place. The self-test pins
       this case.
    """
    best: tuple[int, str] | None = None
    for name, directory in dirs.items():
        prefix = directory + "/"
        if path == directory or path.startswith(prefix):
            depth = len(directory)
            if best is None or depth > best[0]:
                best = (depth, name)
    if best is None:
        return None

    name = best[1]
    remainder = path[len(dirs[name]) :].lstrip("/")
    if remainder in COMPILE_INPUT_FILES or remainder.startswith(COMPILE_INPUT_DIRS):
        return name
    return None


def reverse_closure(seeds: set[str], deps: dict[str, set[str]]) -> set[str]:
    """`seeds` plus every member that transitively depends on a seed."""
    dependents: dict[str, set[str]] = {name: set() for name in deps}
    for name, its_deps in deps.items():
        for dep in its_deps:
            dependents.setdefault(dep, set()).add(name)

    selected = set(seeds)
    frontier = list(seeds)
    while frontier:
        current = frontier.pop()
        for parent in dependents.get(current, ()):
            if parent not in selected:
                selected.add(parent)
                frontier.append(parent)
    return selected


def select(changed: list[str]) -> set[str]:
    """The impacted workspace members for `changed`."""
    paths = [normalize(p) for p in changed]

    if any(p in GLOBAL_INVALIDATORS for p in paths):
        dirs, _deps = load_workspace()
        return set(dirs)

    # Docs-only / non-Rust short circuit: nothing under the workspace prefix
    # can impact a crate, and this path must not pay for `cargo metadata`.
    if not any(p.startswith(WORKSPACE_PREFIX) for p in paths):
        return set()

    dirs, deps = load_workspace()
    seeds = {pkg for p in paths if (pkg := owning_package(p, dirs)) is not None}
    if not seeds:
        return set()
    return reverse_closure(seeds, deps)


# ---------------------------------------------------------------------------
# Self-test (P1-7-S2 falsifiers)
# ---------------------------------------------------------------------------


def self_test() -> int:
    failures: list[str] = []

    def check(label: str, condition: bool, detail: str = "") -> None:
        if condition:
            print(f"  ok   {label}")
        else:
            print(f"  FAIL {label} {detail}")
            failures.append(label)

    print("impacted_crates self-test")

    # Fixture 1: a widely-depended-on carrier selects a large closure.
    t0 = time.perf_counter()
    core = select(["omega_engine/crates_rs/omega_types/src/authority.rs"])
    core_secs = time.perf_counter() - t0
    check(
        "omega_types change selects 30+ members",
        len(core) >= 30,
        f"(selected {len(core)} in {core_secs:.2f}s)",
    )
    check("the changed crate selects itself", "omega_types" in core)

    # Fixture 2: the web product is not a cargo member -- it must select NOTHING.
    # If this selects anything, the selector has reproduced `rust-ci.yml`'s
    # path-filter defect in a new place.
    t0 = time.perf_counter()
    web = select(["omega_engine/products/anomalon_ai/web/app/page.tsx"])
    web_secs = time.perf_counter() - t0
    check("web-only change selects zero crates", web == set(), f"(selected {sorted(web)})")

    # Fixture 3: docs-only short-circuits without touching cargo at all.
    t0 = time.perf_counter()
    docs = select(["docs/readme.md", "sprints/003/kickoff.md"])
    docs_secs = time.perf_counter() - t0
    check("docs-only change selects zero crates", docs == set())
    check(
        "docs-only path costs under 1s (P1-7-S3 budget)",
        docs_secs < 1.0,
        f"({docs_secs:.3f}s)",
    )

    # Fixture 4: a leaf crate must select strictly fewer members than a core one.
    leaf = select(["omega_engine/crates_rs/omega_language_census/src/lib.rs"])
    check(
        "a leaf face selects fewer members than a core carrier",
        0 < len(leaf) < len(core),
        f"(leaf {len(leaf)} vs core {len(core)})",
    )

    # Fixture 5: longest-match, not root-package-swallows-everything.
    check(
        "a crate file does not select only the root package",
        "omega_types" in core and core != {"omega_core"},
    )

    # Fixture 6: build config invalidates everything (fail safe).
    everything = select([".cargo/config.toml"])
    check("global build config selects the whole workspace", len(everything) >= len(core))

    print(
        f"\n{'FAILED' if failures else 'PASSED'}: "
        f"{len(failures)} failure(s); core closure {len(core)} members "
        f"in {core_secs:.2f}s, web {web_secs:.2f}s, docs {docs_secs:.3f}s"
    )
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--changed-from",
        metavar="REF",
        help="derive changed paths from `git diff` against REF (plus staged and unstaged)",
    )
    parser.add_argument("--paths", nargs="*", default=None, help="explicit changed paths")
    parser.add_argument(
        "--cargo-args",
        action="store_true",
        help="emit `-p <crate>` flags for cargo instead of bare names",
    )
    parser.add_argument("--json", action="store_true", help="emit a JSON array")
    parser.add_argument("--test", action="store_true", help="run the built-in self-test")
    args = parser.parse_args()

    if args.test:
        return self_test()

    if args.paths is not None:
        changed = args.paths
    elif args.changed_from:
        changed = changed_paths_from_git(args.changed_from)
    else:
        parser.error("one of --changed-from, --paths, or --test is required")
        return 2

    selected = sorted(select(changed))

    if args.json:
        print(json.dumps(selected))
    elif args.cargo_args:
        print(" ".join(f"-p {name}" for name in selected))
    else:
        for name in selected:
            print(name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
