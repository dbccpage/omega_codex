"""Mechanical PROD-scope bijection report for EPIC-OE-CONTRACT-002 (C2S1-002).

Evidence-only. Does not write contracts. AuthorityEffect: None.
"""

from __future__ import annotations




from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Iterable

# Repo-relative defaults, resolved deterministically from this file's location:
#   <repo>/omega_engine_governance/contracts/c2s1_bijection.py
#
# Resolution must stay inside this repository. A previous version searched the
# filesystem upward for a directory named `contract_canonical_definitions`; that
# directory does not exist here, so the search escaped the repo and bound the
# corpus to an unrelated sibling checkout, reporting that checkout's counts as
# though they were ours. Path resolution here is now purely positional.
_PACKAGE_ROOT = Path(__file__).resolve().parent
_REPO = _PACKAGE_ROOT.parent.parent

# The contracts package directory IS the corpus root: contracts_*/ live directly here.
_DEFAULT_CORPUS = _PACKAGE_ROOT
_DEFAULT_CRATES = _REPO / "omega_engine" / "crates"

# Named exclusions under include set (see prod_contract_scope_set.md)
_SKIP_DIR_NAMES = frozenset(
    {
        "target",
        "omega-review",
        "q-continuum",
        "__pycache__",
        ".git",
    }
)


@dataclass
class BijectionReport:
    authority_effect: str = "None"
    unit: str = "leaf_rs_file"
    crates_root: str = ""
    corpus_root: str = ""
    crate_count: int = 0
    rs_file_count: int = 0
    contract_yaml_count: int = 0
    contracts_with_rust_binding: int = 0
    contracts_with_file_binding: int = 0
    crates: list[str] = field(default_factory=list)
    residuals_open: list[dict[str, str]] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "YAML presence does not prove theorems",
            "Report is measurement not GlobalGreen",
            "Does not auto-write empty contracts",
            "Not monorepo 100% bijection",
        ]
    )

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_markdown(self) -> str:
        lines = [
            "# Bijection report baseline (C2S1-002)",
            "",
            f"**AuthorityEffect:** `{self.authority_effect}`",
            f"**Unit:** `{self.unit}`",
            f"**Crates root:** `{self.crates_root}`",
            f"**Corpus root:** `{self.corpus_root}`",
            "",
            "## Counts",
            "",
            "| Metric | Value |",
            "| --- | ---: |",
            f"| Crates in include | {self.crate_count} |",
            f"| Leaf `.rs` files (scoped) | {self.rs_file_count} |",
            f"| `*.contract.yaml` | {self.contract_yaml_count} |",
            f"| Contracts with `rust_binding` | {self.contracts_with_rust_binding} |",
            f"| Contracts with `crate:`/`file:` binding | {self.contracts_with_file_binding} |",
            "",
            "## Nonclaims",
            "",
        ]
        for n in self.nonclaims:
            lines.append(f"- {n}")
        lines.extend(["", "## Residuals OPEN", ""])
        if not self.residuals_open:
            lines.append("_None recorded._")
        else:
            lines.append("| Code | Detail |")
            lines.append("| --- | --- |")
            for r in self.residuals_open:
                lines.append(f"| `{r.get('code', '')}` | {r.get('detail', '')} |")
        lines.append("")
        lines.append("**AuthorityEffect: `None`.**")
        lines.append("")
        return "\n".join(lines)


def _should_skip_dir(name: str) -> bool:
    return name in _SKIP_DIR_NAMES or name.startswith(".")


def iter_prod_rs_files(crates_root: Path) -> list[Path]:
    out: list[Path] = []
    if not crates_root.is_dir():
        return out
    for crate_dir in sorted(p for p in crates_root.iterdir() if p.is_dir()):
        if _should_skip_dir(crate_dir.name):
            continue
        src = crate_dir / "src"
        if not src.is_dir():
            continue
        for path in src.rglob("*.rs"):
            if any(_should_skip_dir(part) for part in path.parts):
                continue
            out.append(path)
    return out


def iter_contract_yaml(corpus_root: Path) -> list[Path]:
    if not corpus_root.is_dir():
        return []
    return sorted(corpus_root.rglob("*.contract.yaml"))


def count_rust_binding(paths: Iterable[Path]) -> int:
    n = 0
    for p in paths:
        try:
            text = p.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if "rust_binding" in text:
            n += 1
    return n


def count_file_binding(paths: Iterable[Path]) -> int:
    """Count contracts bound to a source file through the `crate:`/`file:` pair.

    `omega.file_contract.v1` documents declare their binding with top-level
    `crate:` and `file:` keys rather than a `rust_binding` block. Counting only
    `rust_binding` therefore understates how much of the corpus is bound.
    """
    n = 0
    for p in paths:
        try:
            lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        except OSError:
            continue
        values: dict[str, str] = {}
        for line in lines:
            key, separator, value = line.partition(":")
            if separator and key in {"crate", "file"}:
                values[key] = value.strip().strip('"').strip("'")
        if values.get("crate") and values.get("file"):
            n += 1
    return n


def list_crates(crates_root: Path) -> list[str]:
    if not crates_root.is_dir():
        return []
    return sorted(
        p.name
        for p in crates_root.iterdir()
        if p.is_dir() and not _should_skip_dir(p.name)
    )


def build_report(
    crates_root: Path | None = None,
    corpus_root: Path | None = None,
) -> BijectionReport:
    crates_root = crates_root or _DEFAULT_CRATES
    corpus_root = corpus_root or _DEFAULT_CORPUS
    crates = list_crates(crates_root)
    rs_files = iter_prod_rs_files(crates_root)
    contracts = iter_contract_yaml(corpus_root)
    with_binding = count_rust_binding(contracts)
    with_file_binding = count_file_binding(contracts)

    residuals: list[dict[str, str]] = []
    # Honest residual: the Rust surface this report is meant to measure against is
    # not present in this repository at all, so a Rust<->contract bijection cannot
    # be computed here. Report that rather than emitting 0 as if it were a measured
    # count of uncontracted modules.
    if not rs_files:
        residuals.append(
            {
                "code": "DEV-NO-RUST-SURFACE",
                "detail": (
                    f"No leaf .rs files under {crates_root}; the Rust crate "
                    "workspace is absent from this repository, so rs_file_count=0 "
                    "is an absence, not a bijection result"
                ),
            }
        )
    # Honest residual: no fail-closed refuse on uncontracted leaf modules yet
    residuals.append(
        {
            "code": "DEV-UNCONTRACTED",
            "detail": (
                f"{len(rs_files)} leaf .rs in scope vs {len(contracts)} "
                "contract.yaml; no 1:1 mechanical refuse gate (C2-S2)"
            ),
        }
    )
    if with_binding < max(1, len(contracts) // 20):
        residuals.append(
            {
                "code": "DEV-BINDING",
                "detail": (
                    f"Only {with_binding}/{len(contracts)} contracts declare "
                    "rust_binding (binding gate is opt-in)"
                ),
            }
        )
    residuals.append(
        {
            "code": "DEV-PARITY-STUB",
            "detail": "Python twin parity classified separately (C2S1-005)",
        }
    )

    return BijectionReport(
        crates_root=str(crates_root),
        corpus_root=str(corpus_root),
        crate_count=len(crates),
        rs_file_count=len(rs_files),
        contract_yaml_count=len(contracts),
        contracts_with_rust_binding=with_binding,
        contracts_with_file_binding=with_file_binding,
        crates=crates,
        residuals_open=residuals,
    )


def write_report_markdown(
    path: Path, report: BijectionReport | None = None
) -> BijectionReport:
    report = report or build_report()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(report.to_markdown(), encoding="utf-8")
    return report
