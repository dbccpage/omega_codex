"""C2-S4 Nomos compliance residual report (honesty / OPEN list).

Finite hunter scope. Reuses S2 binding scan + C2S3 refuse-class catalog.
Does not auto-write contracts. Exit 0 on successful report even if residuals OPEN.
AuthorityEffect: None.
"""

from __future__ import annotations



import argparse
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from omega_engine_governance.contracts import c2s2_uncontracted_refuse as c2s2
from omega_engine_governance.contracts.c2s3_parity_refuse import (
    assert_catalog_complete,
    load_refuse_classes,
)

_PY_PKG = Path(__file__).resolve().parent
_REPO = _PY_PKG.parents[1]
_DEFAULT_SCOPE = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s4"
    / "evidence"
    / "c2s4_hunter_scope.json"
)
_DEFAULT_CORPUS = c2s2._DEFAULT_CORPUS
_DEFAULT_CRATES = _REPO / "omega_engine" / "crates"
_DEFAULT_CLASSES = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s3"
    / "evidence"
    / "c2s3_refuse_classes.json"
)


@dataclass
class ResidualRow:
    code: str
    disposition: str  # OPEN | PARTIAL | CLOSED — C2-S4 defaults OPEN
    detail: str
    crate: str = ""
    path: str = ""
    source: str = "c2s4_compliance"

    def to_ndjson(self) -> str:
        return json.dumps(asdict(self), ensure_ascii=False)


@dataclass
class ComplianceReport:
    authority_effect: str = "None"
    scope_crates: list[str] = field(default_factory=list)
    residual_count: int = 0
    open_count: int = 0
    residuals: list[ResidualRow] = field(default_factory=list)
    catalog_codes: list[str] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Honesty report — exit 0 may still list OPEN residuals",
            "Does not auto-CLOSE residuals",
            "Does not auto-generate contracts",
            "Not monorepo 100% certification",
            "AuthorityEffect None",
        ]
    )

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def residuals_ndjson(self) -> str:
        if not self.residuals:
            return ""
        return "\n".join(r.to_ndjson() for r in self.residuals) + "\n"

    def to_text(self) -> str:
        lines = [
            "C2S4 compliance residual report",
            f"authority_effect: {self.authority_effect}",
            f"scope_crates: {len(self.scope_crates)}",
            f"residual_count: {self.residual_count}",
            f"open_count: {self.open_count}",
            f"catalog_codes: {len(self.catalog_codes)}",
            "",
            "RESIDUALS:",
        ]
        if not self.residuals:
            lines.append("  (none)")
        else:
            for r in self.residuals:
                lines.append(
                    f"  - {r.code} disposition={r.disposition} "
                    f"crate={r.crate} detail={r.detail}"
                )
        lines.append("")
        lines.append("nonclaims:")
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)

    def to_markdown(self) -> str:
        lines = [
            "# C2S4 residual OPEN ledger",
            "",
            f"**authority_effect:** `{self.authority_effect}`",
            f"**scope_crates:** {len(self.scope_crates)}",
            f"**residual_count:** {self.residual_count}",
            f"**open_count:** {self.open_count}",
            "",
            "## Policy",
            "",
            "- Default disposition is **OPEN**.",
            "- C2-S4 does **not** auto-CLOSE residuals.",
            "- CLOSED requires future human ack + evidence path.",
            "",
            "## Counts by code",
            "",
            "| Code | Count |",
            "| --- | ---: |",
        ]
        counts: dict[str, int] = {}
        for r in self.residuals:
            counts[r.code] = counts.get(r.code, 0) + 1
        if not counts:
            lines.append("| _(none)_ | 0 |")
        else:
            for code, n in sorted(counts.items()):
                lines.append(f"| `{code}` | {n} |")
        lines.extend(["", "## Residuals", ""])
        if not self.residuals:
            lines.append("_None._")
        else:
            lines.append("| Code | Disposition | Crate | Detail |")
            lines.append("| --- | --- | --- | --- |")
            for r in self.residuals:
                lines.append(
                    f"| `{r.code}` | {r.disposition} | `{r.crate}` | {r.detail} |"
                )
        lines.extend(
            [
                "",
                "## OEAGS handoff",
                "",
                "- Schema compatible with `ResidualRow` "
                "(code, disposition, detail, path, source).",
                "- Consumer: `omega_contracts.oeags_bijection_residual` "
                "(once/watch append-only).",
                "",
                "**AuthorityEffect: `None`.**",
                "",
            ]
        )
        return "\n".join(lines)


def load_scope(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def run_compliance(
    scope_path: Path | None = None,
    corpus_root: Path | None = None,
    crates_root: Path | None = None,
    classes_path: Path | None = None,
) -> ComplianceReport:
    scope_path = scope_path or _DEFAULT_SCOPE
    corpus_root = corpus_root or _DEFAULT_CORPUS
    crates_root = crates_root or _DEFAULT_CRATES
    if not scope_path.is_file():
        raise FileNotFoundError(f"hunter scope missing: {scope_path}")

    codes = load_refuse_classes(classes_path or _DEFAULT_CLASSES)
    assert_catalog_complete(codes)

    scope = load_scope(scope_path)
    crates = [str(c) for c in (scope.get("crates_in_pass") or [])]
    if not crates:
        raise ValueError("hunter scope crates_in_pass empty")

    bindings = c2s2.collect_rust_bindings(corpus_root)
    residuals: list[ResidualRow] = []

    for crate in crates:
        crate_dir = crates_root / crate
        if not crate_dir.is_dir():
            residuals.append(
                ResidualRow(
                    code="DEV-BINDING",
                    disposition="OPEN",
                    detail=f"crate directory missing under crates/: {crate}",
                    crate=crate,
                    path=str(crate_dir),
                )
            )

    for entry in scope.get("required_bindings") or []:
        crate = str(entry["crate"])
        module = str(entry["module"])
        if crate not in crates:
            continue
        if (crate, module) not in bindings:
            residuals.append(
                ResidualRow(
                    code="DEV-UNCONTRACTED",
                    disposition="OPEN",
                    detail=f"missing rust_binding for {crate}::{module}",
                    crate=crate,
                    path=f"{crate}::{module}",
                )
            )

    for stub in scope.get("parity_stubs") or []:
        residuals.append(
            ResidualRow(
                code=str(stub.get("code") or "DEV-PARITY-STUB"),
                disposition="OPEN",
                detail=str(stub.get("note") or stub.get("surface") or "parity stub"),
                crate="",
                path=str(stub.get("surface") or ""),
                source="c2s4_parity_stub",
            )
        )

    open_n = sum(1 for r in residuals if r.disposition == "OPEN")
    return ComplianceReport(
        scope_crates=crates,
        residual_count=len(residuals),
        open_count=open_n,
        residuals=residuals,
        catalog_codes=codes,
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="C2-S4 compliance residual report (honesty OPEN list)"
    )
    p.add_argument("--scope", type=Path, default=_DEFAULT_SCOPE)
    p.add_argument("--corpus", type=Path, default=_DEFAULT_CORPUS)
    p.add_argument("--crates", type=Path, default=_DEFAULT_CRATES)
    p.add_argument("--classes", type=Path, default=_DEFAULT_CLASSES)
    p.add_argument("--report", type=Path, default=None)
    p.add_argument("--ndjson", type=Path, default=None)
    p.add_argument("--markdown", type=Path, default=None)
    args = p.parse_args(argv)
    try:
        report = run_compliance(
            scope_path=args.scope,
            corpus_root=args.corpus,
            crates_root=args.crates,
            classes_path=args.classes,
        )
    except (OSError, ValueError, FileNotFoundError) as e:
        print(f"c2s4 compliance residual: TOOL FAILURE: {e}")
        return 1

    text = report.to_text()
    print(text)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text, encoding="utf-8")
    if args.ndjson:
        args.ndjson.parent.mkdir(parents=True, exist_ok=True)
        args.ndjson.write_text(report.residuals_ndjson(), encoding="utf-8")
    if args.markdown:
        args.markdown.parent.mkdir(parents=True, exist_ok=True)
        args.markdown.write_text(report.to_markdown(), encoding="utf-8")
    # Honesty report: success even when OPEN residuals exist
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


