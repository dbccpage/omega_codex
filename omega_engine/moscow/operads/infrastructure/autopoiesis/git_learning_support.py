from __future__ import annotations

import fnmatch
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path, PurePosixPath
from omega_engine_operations.use_cases.packaging.sync_cross_host_skills import HOST_SKILL_ROOTS
from omega_engine.moscow.operads.domain.autopoiesis.learning import LearningBlocked, artifact_text_digest
from omega_engine.moscow.operads.domain.autopoiesis.learning_command_error import LearningCommandError
from omega_engine.moscow.operads.domain.autopoiesis.learning_path_error import LearningPathError


def command(root: Path, *args: str) -> str:
    result = subprocess.run(
        args,
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if result.returncode:
        raise LearningCommandError(
            "LEARNING_COMMAND_FAILED",
            f"{args[0]} failed ({result.returncode}): {result.stderr[-2000:]}",
        )
    return result.stdout.strip()


def safe_path(root: Path, relative: str) -> Path:
    name = PurePosixPath(relative)
    if (
        not relative
        or "\\" in relative
        or ":" in relative
        or name.is_absolute()
        or any((p in {"..", ".git"} for p in name.parts))
    ):
        raise LearningPathError("LEARNING_PATH_INVALID", "candidate path escapes its workspace")
    destination = root.joinpath(*name.parts)
    if not destination.resolve().is_relative_to(root.resolve()):
        raise LearningPathError(
            "LEARNING_PATH_INVALID", "candidate path resolves outside its workspace"
        )
    for parent in (destination, *destination.parents):
        if parent == root.parent:
            break
        if parent.is_symlink() or (
            parent.exists() and getattr(parent.stat(), "st_file_attributes", 0) & 1024
        ):
            raise LearningPathError("LEARNING_PATH_INVALID", "candidate path traverses a link")
    return destination


def git_blob(root: Path, reference: str) -> bytes:
    result = subprocess.run(["git", "show", reference], cwd=root, capture_output=True, check=True)
    return result.stdout
