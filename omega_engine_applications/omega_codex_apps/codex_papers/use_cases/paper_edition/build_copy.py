"""Build a paper package in a separate directory and hash what was built.

The source package is only read, so its manuscript, manifests and receipts keep
their bytes. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import shutil
from pathlib import Path
from typing import Any

from .rebuild import rebuild_package

BUILT_SUFFIXES = (".md", ".tex", ".pdf", ".txt", ".zip")
MANIFESTS = ("SHA256SUMS", "MANIFEST.sha256")


def _digests(root: Path) -> dict[str, str]:
    return {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(root.iterdir())
        if path.is_file() and (path.suffix in BUILT_SUFFIXES or path.name in MANIFESTS)
    }


def build_copy(paper_dir: Path, build_dir: Path, verbose: bool = False) -> dict[str, Any]:
    """Copy the package, rebuild the copy, and report each root file it wrote or changed."""
    source, target = paper_dir.resolve(), build_dir.resolve()
    if not source.is_dir():
        raise ValueError(f"Paper directory not found: {source}")
    if target.exists():
        raise ValueError(f"Choose a new build directory: {target}")
    if target.is_relative_to(source):
        raise ValueError("The build directory must be outside the paper package")
    before = _digests(source)
    shutil.copytree(source, target, symlinks=True, ignore=shutil.ignore_patterns("__pycache__", ".lake", ".git"))
    result = rebuild_package(target, verbose=verbose)
    built = {name: digest for name, digest in _digests(target).items() if before.get(name) != digest}
    return {
        "schema": "codex_papers.build_copy.v1",
        "authority_effect": "None",
        "source": str(source),
        "build_dir": str(target),
        "success": bool(result["success"]),
        "steps": result["steps"],
        "errors": result["errors"],
        "sha256_of_built_root_files": built,
    }
