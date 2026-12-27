"""Repo-wide contract URN uniqueness gate.

Every contract loader in this estate assumes the corpus *is*
`omega_engine_governance/contracts/`. Contracts have historically also been
written under crate directories, where no validator sees them. When two files
claim the same `contract_id`, the map URN -> contract stops being a function and
the corpus can no longer be treated as a set of identified objects.

This module scans every `*.contract.yaml` in the repository, not just the
governed tree, and reports any identifier claimed more than once.

Reading or reporting a contract does not promote authority.
AuthorityEffect: None.
"""

from __future__ import annotations




from dataclasses import dataclass, field
from pathlib import Path

import yaml

_PACKAGE_ROOT = Path(__file__).resolve().parent
_REPO_ROOT = _PACKAGE_ROOT.parent.parent

GOVERNED_ROOT_NAME = "omega_engine_governance"

_SKIP_DIR_NAMES = frozenset(
    {
        ".git",
        "__pycache__",
        "node_modules",
        "target",
        ".lake",
        ".venv",
        "worktrees",
    }
)

# Paths holding deliberately synthetic contracts used to exercise loaders. These
# are not part of the corpus and are reported separately rather than gated.
_FIXTURE_MARKERS = ("_fixtures", "_tests_unit", "_tests_integration", "_tests_e2e")


def _is_fixture(relpath: str) -> bool:
    parts = relpath.split("/")
    return any(marker in parts for marker in _FIXTURE_MARKERS)


def _should_skip_dir(name: str) -> bool:
    return name in _SKIP_DIR_NAMES


@dataclass(frozen=True)
class ContractRef:
    relpath: str
    contract_id: str
    is_fixture: bool
    is_governed: bool


@dataclass
class UrnUniquenessReport:
    authority_effect: str = "None"
    repo_root: str = ""
    scanned_files: int = 0
    governed_files: int = 0
    ungoverned_files: int = 0
    fixture_files: int = 0
    duplicates: dict[str, list[str]] = field(default_factory=dict)
    fixture_shadows: dict[str, list[str]] = field(default_factory=dict)
    ungoverned: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.duplicates

    def to_markdown(self) -> str:
        lines = [
            "# Contract URN uniqueness report",
            "",
            f"**AuthorityEffect:** `{self.authority_effect}`",
            f"**Repo root:** `{self.repo_root}`",
            "",
            "| Metric | Value |",
            "| --- | ---: |",
            f"| Contract files scanned | {self.scanned_files} |",
            f"| Under `{GOVERNED_ROOT_NAME}/` | {self.governed_files} |",
            f"| Outside the governed tree | {self.ungoverned_files} |",
            f"| Test fixtures (not gated) | {self.fixture_files} |",
            f"| Duplicate identifiers | {len(self.duplicates)} |",
            "",
        ]
        lines.extend(["## Duplicate identifiers", ""])
        if not self.duplicates:
            lines.append("_None. Every contract_id is claimed by exactly one file._")
        else:
            lines.append("| contract_id | claimed by |")
            lines.append("| --- | --- |")
            for urn in sorted(self.duplicates):
                lines.append(f"| `{urn}` | {'<br>'.join(self.duplicates[urn])} |")
        lines.extend(["", "## Contracts outside the governed tree", ""])
        if not self.ungoverned:
            lines.append("_None._")
        else:
            for rel in sorted(self.ungoverned):
                lines.append(f"- `{rel}`")
        lines.extend(["", "## Fixtures shadowing a live identifier", ""])
        if not self.fixture_shadows:
            lines.append("_None._")
        else:
            for urn in sorted(self.fixture_shadows):
                lines.append(f"- `{urn}` -- {', '.join(self.fixture_shadows[urn])}")
        lines.extend(["", "**AuthorityEffect: `None`.**", ""])
        return "\n".join(lines)


def iter_contract_files(repo_root: Path) -> list[Path]:
    if not repo_root.is_dir():
        return []
    found: list[Path] = []
    stack = [repo_root]
    while stack:
        cur = stack.pop()
        try:
            entries = list(cur.iterdir())
        except OSError:
            continue
        for entry in entries:
            if entry.is_dir():
                if not _should_skip_dir(entry.name) and not entry.name.startswith("."):
                    stack.append(entry)
            elif entry.name.endswith(".contract.yaml"):
                found.append(entry)
    return sorted(found)


def read_contract_ref(path: Path, repo_root: Path) -> ContractRef | None:
    try:
        document = yaml.safe_load(path.read_text(encoding="utf-8-sig"))
    except (OSError, UnicodeError, yaml.YAMLError):
        return None
    if not isinstance(document, dict):
        return None
    contract_id = document.get("contract_id")
    if not isinstance(contract_id, str) or not contract_id.strip():
        return None
    try:
        rel = path.relative_to(repo_root).as_posix()
    except ValueError:
        rel = path.name
    return ContractRef(
        relpath=rel,
        contract_id=contract_id.strip(),
        is_fixture=_is_fixture(rel),
        is_governed=rel.startswith(f"{GOVERNED_ROOT_NAME}/contracts/"),
    )


def build_report(repo_root: Path | None = None) -> UrnUniquenessReport:
    repo_root = repo_root or _REPO_ROOT
    refs = [
        r
        for r in (
            read_contract_ref(p, repo_root) for p in iter_contract_files(repo_root)
        )
        if r is not None
    ]

    corpus = [r for r in refs if not r.is_fixture]
    fixtures = [r for r in refs if r.is_fixture]

    claims: dict[str, list[str]] = {}
    for r in corpus:
        claims.setdefault(r.contract_id, []).append(r.relpath)
    duplicates = {urn: sorted(paths) for urn, paths in claims.items() if len(paths) > 1}

    fixture_shadows: dict[str, list[str]] = {}
    for r in fixtures:
        if r.contract_id in claims:
            fixture_shadows.setdefault(r.contract_id, []).append(r.relpath)

    return UrnUniquenessReport(
        repo_root=str(repo_root),
        scanned_files=len(refs),
        governed_files=sum(1 for r in corpus if r.is_governed),
        ungoverned_files=sum(1 for r in corpus if not r.is_governed),
        fixture_files=len(fixtures),
        duplicates=duplicates,
        fixture_shadows={k: sorted(v) for k, v in fixture_shadows.items()},
        ungoverned=sorted(r.relpath for r in corpus if not r.is_governed),
    )


def write_report_markdown(
    path: Path, report: UrnUniquenessReport | None = None
) -> UrnUniquenessReport:
    if report is None:
        report = build_report()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(report.to_markdown(), encoding="utf-8")
    return report
