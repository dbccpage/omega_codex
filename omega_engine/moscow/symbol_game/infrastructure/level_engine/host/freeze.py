"""Historical freeze-order checks; no active record is rewritten.

AuthorityEffect: None. Git is run here; the order, the byte comparison and
the verdict are the native engine's (``omega_lifts::level_engine::checks``).
"""
import json
import subprocess
from pathlib import Path

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    current_context,
)
from omega_engine_pfp.infrastructure.level_engine.host.native_port import check


def _git(*args: str, repo: Path | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", "-C", str(repo or current_context().require_repository()), *args], capture_output=True, text=True, check=False)


def _ancestor(a: str, b: str, repo: Path | None = None) -> bool:
    return _git("merge-base", "--is-ancestor", a, b, repo=repo).returncode == 0


def _show(answer: dict[str, object]) -> bool:
    lines = answer["lines"]
    if not isinstance(lines, list):
        raise TypeError("the native check answered without lines")
    for line in lines:
        print(line)
    return answer["ok"] is True


def _check_imported(name: str, rec: dict[str, str]) -> bool:
    """An imported round's freeze order, checked in the repository where it
    happened; the imported files must equal that repository's files at its head."""
    src = Path(rec["source_repo"])
    if not (src / ".git").exists():
        return _show(check("freeze_imported", name=name, source=str(src), present=False))
    p, s_, r, head = rec["predictions_frozen"], rec["specs_frozen"], rec["first_records"], rec["head"]
    ancestors = {"predictions_specs": _ancestor(p, s_, src), "specs_records": _ancestor(s_, r, src),
                 "records_head": _ancestor(r, head, src)}
    # The round's frozen files are the ones the source holds at its head: its
    # predictions and its payloads' expectations.  A payload added by a later
    # round is not part of it.
    listed = subprocess.run(["git", "-C", str(src), "ls-tree", "-r", "--name-only", head, "payload"],
                            capture_output=True, text=True, check=False).stdout.split()
    expects = sorted(rel for rel in listed if rel.endswith("/expect.json"))
    files = []
    for rel in ["predictions/FROZEN.json"] + expects:
        shown = subprocess.run(["git", "-C", str(src), "show", f"{head}:{rel}"], capture_output=True, check=False)
        files.append({"rel": rel, "expect": rel in expects, "local": str(current_context().historical_path(rel)),
                      "shown_hex": shown.stdout.hex() if shown.returncode == 0 else None})
    return _show(check("freeze_imported", name=name, source=str(src), present=True, predictions=p, specs=s_,
                       records=r, ancestors=ancestors, files=files))


def _check_local_round(path: Path) -> bool:
    """A round frozen here: its predictions commit changes no record, and the
    records it predicts arrive in a later commit."""
    rel = "research/level_engine/" + path.relative_to(current_context().historical_path("predictions").parent).as_posix()
    # Full history: a round built on a branch reaches main through a merge
    # whose result no longer holds the pre-relocation path, and the default
    # simplification would drop the branch that added it.
    added = _git("log", "--full-history", "--diff-filter=A", "--format=%H", "--", rel).stdout.split()
    touched: list[str] = []
    later: list[str] = []
    if added:
        touched = _git("show", "--name-only", "--format=", added[-1]).stdout.split()
        later = _git("log", "--full-history", "--format=%H", f"{added[-1]}..HEAD", "--",
                     "research/level_engine/bundles").stdout.split()
    return _show(check("freeze_local", rel=rel, added=added, touched=touched, later=later))


def step_freeze() -> bool:
    hist = json.loads(current_context().governance_path("HISTORY.json").read_text(encoding="utf-8"))
    ok = all(_check_imported(name, rec) for name, rec in sorted(hist["imported_rounds"].items()))
    for path in sorted(current_context().historical_path("predictions").glob("FROZEN_*.json")):
        ok = _check_local_round(path) and ok
    return ok

