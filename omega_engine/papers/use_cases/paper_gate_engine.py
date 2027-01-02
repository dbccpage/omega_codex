"""Paper Gate Engine: Autonomous Execution of Finite Unbreakable Gates.

AuthorityEffect: None.

Executes all fully-typed domain rules deterministically against a paper package,
producing machine-readable receipts and human-readable audit diagnostics with
zero reliance on LLM discretion.
"""

from __future__ import annotations

import datetime
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from ..domain.rules import (
    ALL_RULES,
    BasePaperRule,
    NativePaperRule,
    PaperContext,
    RuleResult,
    RuleSeverity,
    evaluate_native,
)
from ..infrastructure.rules.filesystem_package_reader import FilesystemPackageReader


@dataclass(frozen=True)
class GateEngineReceipt:
    """Cryptographic audit receipt produced by the paper gate engine."""

    timestamp_utc: str
    package_name: str
    overall_status: str  # "PASS" or "FAIL"
    total_rules_evaluated: int
    passed_rules_count: int
    failed_rules_count: int
    blocker_count: int
    major_count: int
    minor_count: int
    rule_results: Tuple[RuleResult, ...]
    authority_effect: str = "None"
    nonclaims: List[str] = field(
        default_factory=lambda: [
            "AuthorityEffect: None",
            "Gate execution verifies syntactic, structural and model invariants only",
            "Does not constitute mathematical theorem proof outside checked hypotheses",
        ]
    )

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "timestamp_utc": self.timestamp_utc,
            "package_name": self.package_name,
            "overall_status": self.overall_status,
            "total_rules_evaluated": self.total_rules_evaluated,
            "passed_rules_count": self.passed_rules_count,
            "failed_rules_count": self.failed_rules_count,
            "blocker_count": self.blocker_count,
            "major_count": self.major_count,
            "minor_count": self.minor_count,
            "rule_results": [
                {
                    "rule_id": r.rule_id,
                    "name": r.name,
                    "category": r.category.value,
                    "severity": r.severity.value,
                    "status": r.status.value,
                    "findings": [asdict(f) for f in r.findings],
                    "details": r.details,
                }
                for r in self.rule_results
            ],
            "authority_effect": self.authority_effect,
            "nonclaims": self.nonclaims,
        }

    def to_markdown(self) -> str:
        lines: List[str] = [
            f"# Paper Gate Engine Audit Receipt: {self.package_name}",
            "",
            f"**AuthorityEffect:** {self.authority_effect}  ",
            f"**Timestamp (UTC):** {self.timestamp_utc}  ",
            f"**Overall Status:** **{self.overall_status}**  ",
            f"**Score:** {self.passed_rules_count} / {self.total_rules_evaluated} rules passed  ",
            f"**Defect Counts:** {self.blocker_count} Blockers, {self.major_count} Majors, {self.minor_count} Minors",
            "",
            "## Gate Evaluation Breakdown",
            "",
            "| Rule ID | Rule Name | Category | Severity | Status |",
            "| :--- | :--- | :--- | :--- | :---: |",
        ]
        for r in self.rule_results:
            icon = "PASS" if r.passed else f"**{r.status.value}**"
            lines.append(f"| `{r.rule_id}` | {r.name} | {r.category.value} | {r.severity.value} | {icon} |")

        if self.failed_rules_count > 0:
            lines.extend([
                "",
                "## Actionable Findings & Remediations",
                "",
            ])
            for r in self.rule_results:
                if not r.passed:
                    lines.append(f"### `{r.rule_id}`: {r.name} ({r.severity.value})")
                    for f in r.findings:
                        loc = f" (`{f.file_path}`" + (f":L{f.line_number}" if f.line_number else "") + ")" if f.file_path else ""
                        lines.append(f"- **Finding:** {f.message}{loc}")
                        if f.remediation:
                            lines.append(f"  - **Remediation:** {f.remediation}")
                    lines.append("")

        return "\n".join(lines)


class PaperGateEngine:
    """Orchestrates deterministic evaluation of finite research paper gate rules."""

    def __init__(self, rules: Optional[Sequence[BasePaperRule]] = None) -> None:
        if rules is not None:
            self._rules = tuple(rules)
        else:
            self._rules = tuple(rule_cls() for rule_cls in ALL_RULES)

    @property
    def rules(self) -> Tuple[BasePaperRule, ...]:
        return self._rules

    def evaluate(self, ctx: PaperContext) -> GateEngineReceipt:
        """Evaluate all registered rules against the supplied paper context."""
        results: List[RuleResult] = []
        blockers = 0
        majors = 0
        minors = 0

        native_ids = [rule.rule_id for rule in self._rules if isinstance(rule, NativePaperRule)]
        native = iter(evaluate_native(ctx, native_ids)) if native_ids else iter(())
        for rule in self._rules:
            res = next(native) if isinstance(rule, NativePaperRule) else rule.evaluate(ctx)
            results.append(res)
            if not res.passed:
                if res.severity == RuleSeverity.BLOCKER:
                    blockers += 1
                elif res.severity == RuleSeverity.MAJOR:
                    majors += 1
                else:
                    minors += 1

        overall_status = "PASS" if (blockers == 0 and majors == 0) else "FAIL"
        passed_count = sum(1 for r in results if r.passed)
        failed_count = sum(1 for r in results if not r.passed)
        pkg_name = ctx.package_dir.name if ctx.package_dir else "virtual_package"

        return GateEngineReceipt(
            timestamp_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
            package_name=pkg_name,
            overall_status=overall_status,
            total_rules_evaluated=len(self._rules),
            passed_rules_count=passed_count,
            failed_rules_count=failed_count,
            blocker_count=blockers,
            major_count=majors,
            minor_count=minors,
            rule_results=tuple(results),
        )

    def evaluate_directory(self, package_dir: Path) -> GateEngineReceipt:
        """Evaluate all rules on a real paper directory."""
        ctx = PaperContext.from_dir(package_dir, FilesystemPackageReader())
        return self.evaluate(ctx)
