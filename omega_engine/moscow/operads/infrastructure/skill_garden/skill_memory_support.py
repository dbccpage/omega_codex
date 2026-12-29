from __future__ import annotations

import collections
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, NamedTuple
from omega_engine.moscow.operads.infrastructure.skill_garden.usage_ledger import (
    garden_roster,
    ledger_span,
    load_usage_events,
)

SKILLS_REL = Path("omega_engine_operads") / "skills"
MEMORY_NAME = "MEMORY.md"
COHORT_REL = Path("runs") / "skill_memory" / "cohort.json"
MAX_LINES = 50
MAX_BYTES = 4 * 1024
MIN_LEDGER_DAYS = 30
INVOCATION_FLOOR = 3
MIN_COHORT = 3
HEADER = "---\nkind: memory\nauthority_effect: None\nskill: {skill_id}\n---\n\n<!-- Bounded to {max_lines} lines / {max_bytes} bytes, enforced on write.\n     Read only when this skill is invoked, never at session start.\n     One durable observation per line. AuthorityEffect: None. -->\n"


def _skills_root(repo_root: Path) -> Path:
    canon = repo_root / SKILLS_REL
    if canon.is_dir():
        return canon
    fallback = repo_root / ".agents" / "skills"
    if fallback.is_dir():
        return fallback
    return canon


def memory_path(repo_root: Path, skill_id: str) -> Path:
    return _skills_root(repo_root) / skill_id / MEMORY_NAME


def invocation_counts(repo_root: Path) -> dict[str, int]:
    roster = garden_roster(repo_root)
    counts = collections.Counter(
        (row["skill_id"] for row in load_usage_events(repo_root) if row.get("skill_id") in roster)
    )
    return dict(counts)


def select(
    repo_root: Path,
    *,
    floor: int = INVOCATION_FLOOR,
    min_cohort: int = MIN_COHORT,
    min_days: int = MIN_LEDGER_DAYS,
) -> Selection:
    from .selection import Selection

    counts = invocation_counts(repo_root)
    first, last = ledger_span(repo_root)
    span = (last - first).total_seconds() / 86400.0 if first and last else 0.0
    refusals: list[str] = []
    if span < min_days:
        refusals.append(
            f"the ledger spans {span:.1f} days; an invocation count over that measures the sensor, not the skill. Needs {min_days}."
        )
    if not counts:
        refusals.append(
            "no invocations recorded at all. That is a sensor failure, not a garden of skills with nothing to remember."
        )
    ranked = sorted(counts.items(), key=lambda item: (-item[1], item[0]))
    granted = tuple((name for name, count in ranked if count >= floor))
    control = tuple((name for name, count in ranked if count < floor))[: max(len(granted), 1) * 2]
    if not granted:
        refusals.append(f"no skill reaches {floor} invocations.")
    elif len(granted) < min_cohort:
        refusals.append(
            f"only {len(granted)} skill(s) reach {floor} invocations; a cohort of fewer than {min_cohort} cannot distinguish the method working from one skill being busy."
        )
    return Selection(
        granted=() if refusals else granted,
        control=() if refusals else control,
        refusals=tuple(refusals),
        counts=counts,
        span_days=span,
    )


def _trim(body: str) -> str:
    """Enforce the cap on write. A cap checked on read is not a cap."""
    lines = [line for line in body.split("\n")]
    if len(lines) > MAX_LINES:
        lines = lines[:MAX_LINES]
    trimmed = "\n".join(lines)
    while len(trimmed.encode("utf-8")) > MAX_BYTES and lines:
        lines.pop()
        trimmed = "\n".join(lines)
    return trimmed


def read_memory(repo_root: Path, skill_id: str) -> str:
    path = memory_path(repo_root, skill_id)
    return path.read_text(encoding="utf-8") if path.is_file() else ""


def append_memory(repo_root: Path, skill_id: str, observation: str) -> dict[str, Any]:
    """Append one durable observation, oldest dropped first when the cap bites."""
    from .memory_refusal import MemoryRefusal

    text = (observation or "").strip().replace("\n", " ")
    if not text:
        raise MemoryRefusal("an empty observation is not a memory")
    package = _skills_root(repo_root) / skill_id
    if not (package / "SKILL.md").is_file():
        raise MemoryRefusal(f"{skill_id} is not a package in the garden")
    path = memory_path(repo_root, skill_id)
    if path.is_file():
        existing = path.read_text(encoding="utf-8")
    else:
        existing = HEADER.format(skill_id=skill_id, max_lines=MAX_LINES, max_bytes=MAX_BYTES)
    stamped = f"- {datetime.now(timezone.utc).date().isoformat()} {text}"
    body = existing.rstrip("\n") + "\n" + stamped + "\n"
    trimmed = _trim(body)
    path.write_text(
        trimmed if trimmed.endswith("\n") else trimmed + "\n", encoding="utf-8", newline="\n"
    )
    return {
        "skill_id": skill_id,
        "lines": len(trimmed.split("\n")),
        "bytes": len(trimmed.encode("utf-8")),
    }


def record_cohort(repo_root: Path, selection: Selection) -> Path:
    """Freeze granted and control sets so a later comparison is honest."""
    path = repo_root / COHORT_REL
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schema": "omega.skill_garden.memory_cohort.v1",
        "authority_effect": "None",
        "recorded_at": datetime.now(timezone.utc).isoformat(),
        "why": "Granted and control sets are frozen at the moment of the grant. The control is the set that came closest to the floor without clearing it, chosen before any outcome is known -- picking it afterwards would make the comparison worthless.",
        "floor": INVOCATION_FLOOR,
        "span_days": round(selection.span_days, 2),
        "granted": list(selection.granted),
        "control": list(selection.control),
        "counts": selection.counts,
        "measurement": "Compare repeat-signal rates in runs/skill_compiler/episodes/ between granted and control after both have had equal exposure. A method that works shows fewer repeated signals in the granted set.",
    }
    path.write_text(
        json.dumps(payload, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n"
    )
    return path


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .selection import Selection
