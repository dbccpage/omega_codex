"""Measure the two quantities EPIC-OE-CWGATE-001's open obligations turn on.

The epic asks for two dispositions. Neither is decided here -- a disposition is
a human decision and this module has `AuthorityEffect: None`. What was missing
was not the decision but the evidence: the epic stated three counts, and all
three were wrong when measured (25 vs 26 prose-only manifests, 52 vs 56 records
carrying indicators, 12,386 vs 12,390 records in scope). An argument from those
numbers would have been an argument from fiction.

So this reports, and a test pins what it reports. Two readers:

`partition_manifests` splits the agent manifests three ways by how they carry
immunity evidence. `cognitive_warfare_gate.py` reads exactly two frontmatter
keys and nothing else, so a manifest whose immunity lives in prose is invisible
to the gate no matter how carefully that prose is written.

`indicator_coverage` counts the exploit records carrying detection indicators.
It reads the nested path, and separately probes the top level, because
`detection_indicators` is not a top-level field: a reader aimed there returns
zero from a corpus of 11,618 and would report perfect health for an empty set.
"""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[2]
if __package__ in (None, "") and str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (  # noqa: E402
    EXPLOITS_SUBPATH,
)

AGENTS_DIR = ROOT_DIR / ".agents" / "agents"
EXPLOITS_PATH = ROOT_DIR / EXPLOITS_SUBPATH

# The two keys cognitive_warfare_manifests.py parses out of manifest frontmatter.
# Kept identical to that module's _DECLARATION_KEY on purpose: if the parser's
# vocabulary changes, this report must change with it or it measures a
# distinction the parser no longer draws.
DECLARED_KEYS = ("attack_vectors", "immune_countermeasures")
_DECLARED = re.compile(
    r"^(?:" + "|".join(DECLARED_KEYS) + r")\s*:", re.MULTILINE
)
# A heading whose text mentions immunity -- a prose section, not a passing word.
_PROSE_SECTION = re.compile(r"^#{1,6} .*immun", re.MULTILINE | re.IGNORECASE)


class DispositionReportError(RuntimeError):
    """A source could not be read as the report requires.

    Raised rather than skipped. A malformed record silently dropped would lower
    the denominator and read as improved coverage, which is the failure this
    whole epic exists to prevent.
    """

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code


@dataclass(frozen=True)
class ManifestPartition:
    """How each agent manifest carries its immunity evidence."""

    declared: tuple[str, ...]
    prose_only: tuple[str, ...]
    neither: tuple[str, ...]

    @property
    def total(self) -> int:
        return len(self.declared) + len(self.prose_only) + len(self.neither)

    def is_partition_of(self, names: set[str]) -> bool:
        """True when the three buckets tile `names` exactly and overlap nowhere."""
        buckets = (set(self.declared), set(self.prose_only), set(self.neither))
        union: set[str] = set()
        for bucket in buckets:
            if union & bucket:
                return False
            union |= bucket
        return union == names


@dataclass(frozen=True)
class IndicatorCoverage:
    """Detection-indicator coverage over the exploit corpus.

    `records` counts lines; `distinct_uids` counts identities. They are not the
    same number and the gap is not small: 11,618 lines carry 5,067 uids, and one
    uid appears 28 times. `cognitive_warfare_gate.py` deduplicates by uid, so
    "records in scope" is ambiguous unless it says which it means -- and a
    canary bank sized from the line count would be sized against identities
    that do not exist.
    """

    records: int
    distinct_uids: int
    duplicated_uids: int
    with_indicators: int
    uids: tuple[str, ...]
    top_level_hits: int
    present_but_empty: int


def partition_manifests(agents_dir: Path | None = None) -> ManifestPartition:
    directory = Path(agents_dir) if agents_dir is not None else AGENTS_DIR
    if not directory.is_dir():
        raise DispositionReportError(
            "AGENTS_DIR_MISSING", f"agent manifest directory is missing: {directory}"
        )

    declared: list[str] = []
    prose_only: list[str] = []
    neither: list[str] = []
    for path in sorted(directory.glob("*.md")):
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as exc:
            raise DispositionReportError(
                "MANIFEST_UNREADABLE", f"{path.name} could not be read: {exc}"
            ) from exc
        if _DECLARED.search(text):
            declared.append(path.name)
        elif _PROSE_SECTION.search(text):
            prose_only.append(path.name)
        else:
            neither.append(path.name)

    return ManifestPartition(
        declared=tuple(declared),
        prose_only=tuple(prose_only),
        neither=tuple(neither),
    )


def indicator_coverage(exploits_path: Path | None = None) -> IndicatorCoverage:
    path = Path(exploits_path) if exploits_path is not None else EXPLOITS_PATH
    if not path.is_file():
        raise DispositionReportError(
            "EXPLOITS_MISSING", f"exploit catalog is missing: {path}"
        )

    records = 0
    uids: list[str] = []
    all_uids: Counter[str] = Counter()
    top_level = 0
    empty = 0
    with path.open("r", encoding="utf-8") as handle:
        for lineno, line in enumerate(handle, start=1):
            stripped = line.strip()
            if not stripped:
                continue
            try:
                record = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise DispositionReportError(
                    "MALFORMED_RECORD",
                    f"{path.name} line {lineno} is not valid JSON: {exc.msg}",
                ) from exc
            if not isinstance(record, dict):
                raise DispositionReportError(
                    "MALFORMED_RECORD",
                    f"{path.name} line {lineno} is not a JSON object",
                )
            records += 1
            all_uids[str(record.get("uid", f"line-{lineno}"))] += 1

            if "detection_indicators" in record:
                top_level += 1

            properties = record.get("properties")
            if not isinstance(properties, dict):
                continue
            if "detection_indicators" not in properties:
                continue
            value = properties["detection_indicators"]
            # Present but empty is not coverage. A record declaring an empty
            # list has authored nothing, and counting it would let the corpus
            # look canary-ready while no canary could be generated from it.
            if value:
                uids.append(str(record.get("uid", f"line-{lineno}")))
            else:
                empty += 1

    return IndicatorCoverage(
        records=records,
        distinct_uids=len(all_uids),
        duplicated_uids=sum(1 for c in all_uids.values() if c > 1),
        with_indicators=len(uids),
        uids=tuple(uids),
        top_level_hits=top_level,
        present_but_empty=empty,
    )


def main() -> int:
    """Print both reports. Reads only; writes nothing, decides nothing."""
    partition = partition_manifests()
    coverage = indicator_coverage()
    print("manifest immunity evidence")
    print(f"  declared keys      : {len(partition.declared)}")
    print(f"  prose section only : {len(partition.prose_only)}")
    print(f"  neither            : {len(partition.neither)}")
    print(f"  total manifests    : {partition.total}")
    print()
    print("detection indicator coverage")
    print(f"  records (lines)         : {coverage.records}")
    print(f"  distinct uids           : {coverage.distinct_uids}")
    print(f"  duplicated uids         : {coverage.duplicated_uids}")
    print(f"  with indicators (nested): {coverage.with_indicators}")
    print(f"  present but empty       : {coverage.present_but_empty}")
    print(f"  top-level field present : {coverage.top_level_hits}")
    print()
    print("AuthorityEffect: None. This reports evidence; it decides no disposition.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
