"""Scope WDP baseline checks by exact Git tree identity against the trusted base.

AuthorityEffect: None. An unchanged tree is not a baseline-match certification.
"""

from __future__ import annotations

import argparse
import subprocess
from pathlib import Path

PAPER = (
    "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/"
    "000_witnessed_difference_programme"
)


def _git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.PIPE)


def _paper_tree(root: Path, commit: str) -> bytes | None:
    entry = _git(root, "ls-tree", "-z", commit, "--", PAPER)
    if not entry:
        return None
    metadata, path = entry.rstrip(b"\0").split(b"\t", 1)
    mode, kind, object_id = metadata.split()
    if path.decode("utf-8") != PAPER or mode != b"040000" or kind != b"tree":
        return None
    return object_id


def unchanged_paper_tree(root: Path, base: str) -> bool:
    """Refuse invalid revisions; missing or replaced paper trees require strict checks."""
    base_commit = _git(root, "rev-parse", "--verify", "--end-of-options", base + "^{commit}").decode().strip()
    head_commit = _git(root, "rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    base_tree = _paper_tree(root, base_commit)
    return base_tree is not None and base_tree == _paper_tree(root, head_commit)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    args = parser.parse_args(argv)
    unchanged = unchanged_paper_tree(args.root, args.base)
    print("changed=" + ("false" if unchanged else "true"))
    if unchanged:
        print("WDP tree is byte-identical to trusted base; baseline comparison NOT_APPLICABLE.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
