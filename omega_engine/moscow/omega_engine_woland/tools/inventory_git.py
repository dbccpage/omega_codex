"""Read inventory sources at an immutable Git commit without changing the checkout."""

from __future__ import annotations

import os
import re
import subprocess
from collections.abc import Iterable
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

_OID = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})")


@dataclass(frozen=True)
class GitBlob:
    oid: str
    data: bytes

    @property
    def text(self) -> str:
        return self.data.decode("utf-8")


def read_blobs(root: Path, revision: str, paths: Iterable[str]) -> dict[str, GitBlob]:
    """Return the named blobs from the supplied tree, independent of working-file edits."""
    if not isinstance(revision, str) or _OID.fullmatch(revision) is None:
        raise ValueError("source revision must be a full commit object ID")
    names = list(dict.fromkeys(paths))
    for name in names:
        if (
            not isinstance(name, str)
            or set(name.split("/")) & {"", ".", ".."}
            or any(char in name for char in "\\:\x00\r\n")
        ):
            raise ValueError(f"expected a repository-relative path: {name!r}")

    queries = [revision, *(f"{revision}:{name}" for name in names)]
    env = os.environ.copy()
    for key in (
        "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
    ):
        env.pop(key, None)
    env.update(GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    try:
        proc = subprocess.run(
            ["git", "--no-replace-objects", "-C", str(root), "cat-file", "--batch"],
            input=("\n".join(queries) + "\n").encode("utf-8"), capture_output=True,
            timeout=45, env=env, check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError(f"cannot read Git objects in {root}: {exc}") from exc
    if proc.returncode:
        detail = proc.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"cannot read Git objects in {root}: {detail}")

    output = BytesIO(proc.stdout)
    result = {}
    for query in queries:
        line = output.readline().rstrip(b"\n")
        if line.endswith(b" missing"):
            if query == revision:
                raise ValueError(f"missing Git commit {revision}")
            raise ValueError(f"missing Git blob {query}")
        oid, kind, count = line.split(b" ")
        size = int(count)
        data = output.read(size)
        if len(data) != size or output.read(1) != b"\n":
            raise ValueError(f"incomplete Git object {query}")
        if query == revision:
            if kind != b"commit" or oid.decode("ascii") != revision:
                raise ValueError(f"requested object is not a commit: {revision}")
        else:
            if kind != b"blob":
                raise ValueError(f"expected a Git blob at {query}")
            result[query.partition(":")[2]] = GitBlob(oid.decode("ascii"), data)
    return result
