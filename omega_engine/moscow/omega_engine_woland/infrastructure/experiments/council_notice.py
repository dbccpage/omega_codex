"""Council-notice adapters. The default emits nothing. AuthorityEffect: None."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.council_notice import (
    CouncilNoticeV1,
    NoticeSnapshotV1,
    notice_path_kept,
)

_LOCUS = "omega_engine_woland.infrastructure.experiments.council_notice"


class NullCouncilNotice:
    """Spine default. It records no notice and writes no file."""

    def before_run(self) -> Result[NoticeSnapshotV1, Refusal]:
        return Ok(NoticeSnapshotV1())

    def after_run(
        self, snapshot: NoticeSnapshotV1, *, run_key: str
    ) -> Result[CouncilNoticeV1 | None, Refusal]:
        return Ok(None)


class GitTrackedCouncilNotice:
    """Notice only tracked Woland paths that changed between the two snapshots."""

    def __init__(self, repo: Path, *, sink: Path) -> None:
        self.repo = Path(repo)
        self.sink = Path(sink)

    def _git(self, *args: str) -> str:
        proc = subprocess.run(
            ["git", *args],
            cwd=self.repo,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "git failed").strip()
            raise RuntimeError(detail)
        return proc.stdout

    def before_run(self) -> Result[NoticeSnapshotV1, Refusal]:
        try:
            index_text = self._git("ls-files", "-s")
        except Exception as exc:
            return Err(Refusal("COUNCIL_NOTICE_FAILED", f"{type(exc).__name__}: {exc}", _LOCUS))
        return Ok(NoticeSnapshotV1(index_text=index_text))

    def after_run(
        self, snapshot: NoticeSnapshotV1, *, run_key: str
    ) -> Result[CouncilNoticeV1 | None, Refusal]:
        try:
            dirty = self._git("diff", "--name-only")
            staged = self._git("diff", "--name-only", "--cached")
            index_text = self._git("ls-files", "-s")
        except Exception as exc:
            return Err(Refusal("COUNCIL_NOTICE_FAILED", f"{type(exc).__name__}: {exc}", _LOCUS))
        names: set[str] = set()
        for blob in (dirty, staged):
            names.update(line.strip() for line in blob.splitlines() if line.strip())
        if index_text != snapshot.index_text:
            before = set(snapshot.index_text.splitlines())
            after = set(index_text.splitlines())
            for line in before.symmetric_difference(after):
                if "\t" in line:
                    names.add(line.split("\t", 1)[1].strip())
        kept = tuple(sorted(name for name in names if notice_path_kept(name)))
        if not kept:
            return Ok(None)
        notice = CouncilNoticeV1.build(run_key=run_key, changed_paths=kept)
        try:
            self.sink.parent.mkdir(parents=True, exist_ok=True)
            line = json.dumps(
                {
                    "addressed_councils": list(notice.addressed_councils),
                    "authority_effect": notice.authority_effect,
                    "changed_paths": list(notice.changed_paths),
                    "motion_sha256": notice.motion_sha256,
                    "motion_text": notice.motion_text,
                    "notice_id": notice.notice_id,
                    "run_key": notice.run_key,
                },
                sort_keys=True,
                separators=(",", ":"),
                ensure_ascii=True,
            )
            with self.sink.open("a", encoding="utf-8", newline="\n") as handle:
                handle.write(line + "\n")
        except Exception as exc:
            return Err(Refusal("COUNCIL_NOTICE_FAILED", f"{type(exc).__name__}: {exc}", _LOCUS))
        return Ok(notice)


__all__ = ["GitTrackedCouncilNotice", "NullCouncilNotice"]
