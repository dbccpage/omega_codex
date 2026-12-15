"""Paper Gate Suite CLI & Deterministic Evaluator.

AuthorityEffect: None.

Discovers and evaluates finite unbreakable gate rules across all active paper deposit
directories in the repository.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import List, Sequence

from .paper_gate_engine import GateEngineReceipt, PaperGateEngine


def _configure_console_utf8() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            try:
                reconfigure(encoding="utf-8")
            except (OSError, ValueError):
                pass


def discover_active_paper_deposits(repo_root: Path) -> List[Path]:
    """Discover all active paper deposit package directories under omega_engine_atlas."""
    deposits: List[Path] = []

    atlas_root = repo_root / "omega_engine_atlas"
    if atlas_root.is_dir():
        for verify_script in sorted(atlas_root.rglob("verify_deposit.py")):
            paper_dir = verify_script.parent
            posix = paper_dir.as_posix()
            if "docs/source_archive" in posix or "_kits" in posix or "author_review" in posix:
                continue
            if paper_dir not in deposits:
                deposits.append(paper_dir)

    return sorted(deposits, key=lambda p: p.as_posix())


def run_paper_gate(
    directories: Sequence[Path],
    rule_id_filter: str | None = None,
    verbose: bool = False,
) -> int:
    """Run paper gate suite across specified directories and print report."""
    _configure_console_utf8()
    engine = PaperGateEngine()
    if rule_id_filter:
        filtered_rules = tuple(r for r in engine.rules if r.rule_id == rule_id_filter)
        if not filtered_rules:
            print(f"Error: Rule ID '{rule_id_filter}' not found among registered rules.")
            return 2
        engine = PaperGateEngine(rules=filtered_rules)

    total_packages = len(directories)
    passed_packages = 0
    failed_packages = 0
    total_blockers = 0
    receipts: List[GateEngineReceipt] = []

    print(f"=== PAPER GATE SUITE ({total_packages} packages, {len(engine.rules)} rules) ===")

    for pkg_dir in directories:
        receipt = engine.evaluate_directory(pkg_dir)
        receipts.append(receipt)
        status_str = "PASS" if receipt.overall_status == "PASS" else "FAIL"
        if receipt.overall_status == "PASS":
            passed_packages += 1
        else:
            failed_packages += 1
            total_blockers += receipt.blocker_count

        pkg_label = pkg_dir.name
        print(
            f"[{status_str}] {pkg_label} "
            f"({receipt.passed_rules_count}/{receipt.total_rules_evaluated} rules passed"
            + (f", {receipt.blocker_count} blockers" if receipt.blocker_count else "")
            + ")"
        )

        if verbose or (receipt.overall_status != "PASS" and rule_id_filter):
            for r in receipt.rule_results:
                if not r.passed:
                    for f in r.findings:
                        loc = f" ({f.file_path}:L{f.line_number})" if f.file_path else ""
                        print(f"       -> [{r.rule_id}] {f.message}{loc}")

    print("=" * 60)
    print(
        f"Summary: {passed_packages}/{total_packages} packages passed "
        f"({failed_packages} failed, {total_blockers} blockers total)"
    )

    return 0 if failed_packages == 0 else 1


def main() -> int:
    _configure_console_utf8()
    parser = argparse.ArgumentParser(description="Run research paper gate suite across paper packages")
    parser.add_argument("directories", nargs="*", type=Path, help="Explicit paper directories to test")
    parser.add_argument("--repo-root", type=Path, default=Path("."), help="Repository root path")
    parser.add_argument("--rule", type=str, default=None, help="Filter evaluation to a specific rule ID")
    parser.add_argument("--verbose", "-v", action="store_true", help="Print detailed findings")

    args = parser.parse_args()

    if args.directories:
        targets = [d.resolve() for d in args.directories]
    else:
        repo_root = args.repo_root.resolve()
        targets = discover_active_paper_deposits(repo_root)

    if not targets:
        print("No active paper deposit directories found.")
        return 0

    return run_paper_gate(targets, rule_id_filter=args.rule, verbose=args.verbose)


if __name__ == "__main__":
    sys.exit(main())
