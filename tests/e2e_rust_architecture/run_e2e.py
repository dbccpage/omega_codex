"""Canonical CLI orchestrator for the `code/rust` 4-tier E2E verification suite."""

from __future__ import annotations

import argparse
import io
import json
import os
import re
import sys
import tempfile
import time
import unittest
from collections.abc import Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

sys.dont_write_bytecode = True

_SUITE_DIR = Path(__file__).resolve().parent


def _harness() -> ModuleType:
    if __package__:
        from . import harness as mod
    else:
        import harness as mod
    return mod


_FEATURE_RE = re.compile(r"^F(?:0[1-9]|1[0-3])$")
_TIER_NAMES = ("1", "2", "3", "4")


def normalize_feature_arg(raw: str | None) -> str | None:
    """Validate and normalize `--feature` (`F01`..`F13`, case-insensitive)."""
    if raw is None:
        return None
    val = raw.strip().upper()
    if not _FEATURE_RE.match(val):
        raise ValueError(f"Invalid --feature {raw!r}; expected F01..F13")
    return val


def _iter_test_cases(suite: unittest.TestSuite) -> list[unittest.TestCase]:
    cases: list[unittest.TestCase] = []
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            cases.extend(_iter_test_cases(item))
        else:
            cases.append(item)
    return cases


def _load_file_suite(py_file: Path) -> unittest.TestSuite:
    loader = unittest.TestLoader()
    if __package__:
        pkg_depth = len(__package__.split("."))
        top_level_dir = _SUITE_DIR.parents[pkg_depth - 1]
    else:
        top_level_dir = _SUITE_DIR
    try:
        return loader.discover(
            start_dir=str(_SUITE_DIR),
            pattern=py_file.name,
            top_level_dir=str(top_level_dir),
        )
    except Exception as exc:
        failed_cls = getattr(unittest.loader, "_FailedTest", None)
        mod_name = f"{__package__}.{py_file.stem}" if __package__ else py_file.stem
        if isinstance(failed_cls, type):
            return unittest.TestSuite([failed_cls(mod_name, exc)])
        raise


def _is_failed_test(case: unittest.TestCase) -> bool:
    failed_cls = getattr(unittest.loader, "_FailedTest", None)
    if isinstance(failed_cls, type) and isinstance(case, failed_cls):
        return True
    return type(case).__name__ == "_FailedTest"


def _matches_feature(case: unittest.TestCase, feature: str | None, tier_key: str) -> bool:
    if feature is None or tier_key == "selftest" or _is_failed_test(case):
        return True
    name = getattr(case, "_testMethodName", "")
    f_lower = feature.lower()
    if tier_key in {"tier1", "tier2"}:
        prefix = f"test_t{tier_key[-1]}_{f_lower}_"
        return name.lower().startswith(prefix)
    doc = case.shortDescription() or ""
    full_doc = getattr(getattr(case, name, None), "__doc__", "") or ""
    return feature in name.upper() or feature in doc.upper() or feature in full_doc.upper()


def _discover_tier_suite(
    tier_key: str,
    patterns: Sequence[str],
    feature: str | None,
) -> tuple[unittest.TestSuite, int]:
    suite = unittest.TestSuite()
    matched_count = 0
    for pattern in patterns:
        for py_file in sorted(_SUITE_DIR.glob(pattern)):
            loaded = _load_file_suite(py_file)
            for case in _iter_test_cases(loaded):
                if _matches_feature(case, feature, tier_key):
                    suite.addTest(case)
                    matched_count += 1
    return suite, matched_count


def _run_suite(suite: unittest.TestSuite, *, verbosity: int) -> dict[str, Any]:
    buf = io.StringIO()
    stream = sys.stdout if verbosity >= 2 else buf
    runner = unittest.TextTestRunner(stream=stream, verbosity=2 if verbosity >= 1 else 1)
    result = runner.run(suite)
    failures = [{"test": str(t), "trace": tb} for t, tb in result.failures]
    errors = [{"test": str(t), "trace": tb} for t, tb in result.errors]
    if verbosity == 1 and (failures or errors):
        for item in failures:
            sys.stdout.write(f"[FAIL] {item['test']}\n{item['trace']}")
        for item in errors:
            sys.stdout.write(f"[ERROR] {item['test']}\n{item['trace']}")
    return {
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
        "passed": result.wasSuccessful(),
        "failure_details": failures,
        "error_details": errors,
    }


def _run_live_diagnostic_probe(repo_root: Path) -> dict[str, Any]:
    """Run non-blocking live diagnostic scanners on `repo_root` without mutating files."""
    rust_root = repo_root / "code/rust"
    h = _harness()
    start = time.monotonic()
    info: dict[str, Any] = {}
    try:
        meta = h.run_cargo_metadata(rust_root, locked=True, no_deps=True)
        info["cargo_no_deps_packages"] = len(meta.get("packages", []))
    except h.CargoCommandError as exc:
        info["cargo_no_deps_error"] = str(exc)

    tier_violations = h.validate_tier_dag(rust_root)
    loose_root = h.find_loose_root_rs(rust_root)
    missing_lints = h.check_crate_lints_inheritance(rust_root)
    mub_hits = h.scan_mub_containment(repo_root, strict_subcrate_layout=True)
    path_escapes = h.find_path_and_include_escapes(rust_root)
    oot_targets = h.find_out_of_tree_targets(rust_root)
    orphan_manifests = h.find_orphan_manifests_and_lockfiles(rust_root)
    twins = h.scan_twin_crates_and_misplaced_domains(rust_root)
    dup_primitives = h.scan_canonical_primitive_duplicates(rust_root)
    dir_moves = h.parse_and_validate_directory_moves(repo_root)

    counts = {
        "loose_root_rs": len(loose_root),
        "tier_violations": len(tier_violations),
        "missing_workspace_lints": len(missing_lints),
        "mub_containment_hits": len(mub_hits),
        "path_and_include_escapes": len(path_escapes),
        "out_of_tree_targets": len(oot_targets),
        "orphan_manifests_and_lockfiles": len(orphan_manifests),
        "twin_and_misplaced_hits": len(twins),
        "duplicate_primitives": len(dup_primitives),
        "directory_moves_errors": len(dir_moves.errors),
    }
    info["counts"] = counts
    info["total_findings"] = sum(counts.values())
    info["duration_s"] = round(time.monotonic() - start, 3)
    return info


def _atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    resolved = path.resolve()
    resolved.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".e2e_report_", suffix=".tmp", dir=str(resolved.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            json.dump(payload, handle, indent=2)
            handle.write("\n")
        os.replace(tmp_path, resolved)
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)


def build_arg_parser() -> argparse.ArgumentParser:
    """Create CLI argument parser for `run_e2e.py`."""
    parser = argparse.ArgumentParser(
        prog="run_e2e.py",
        description="Execute opaque-box 4-tier E2E checks for the code/rust 8-tier architecture.",
    )
    parser.add_argument(
        "--mode",
        choices=("self-test", "fixture", "live"),
        default="live",
        help="Execution mode (default: live).",
    )
    parser.add_argument(
        "--tier",
        choices=(*_TIER_NAMES, "all"),
        default="all",
        help="Tier subset to execute (1, 2, 3, 4, or all).",
    )
    parser.add_argument(
        "--feature",
        default=None,
        help="Optional feature filter (F01..F13).",
    )
    parser.add_argument(
        "--json-report",
        type=Path,
        default=None,
        help="Optional path to write atomic JSON execution report (use /tmp/... to keep repo clean).",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="count",
        default=0,
        help="Increase test runner output verbosity.",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entrypoint returning `0` pass, `1` failure, or `2` usage/prereq/empty-live error."""
    sys.dont_write_bytecode = True
    parser = build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        feature = normalize_feature_arg(args.feature)
    except ValueError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2

    selected_tiers = _TIER_NAMES if args.tier == "all" else (args.tier,)
    tier_globs = {
        "1": ("test_tier1_*.py",),
        "2": ("test_tier2_*.py",),
        "3": ("test_tier3_*.py",),
        "4": ("test_tier4_*.py",),
    }

    h = _harness()
    target_env_mode = "fixture" if args.mode in {"self-test", "fixture"} else "live"
    old_env_mode = os.environ.get(h.ENV_E2E_MODE)
    os.environ[h.ENV_E2E_MODE] = target_env_mode

    report: dict[str, Any] = {
        "mode": args.mode,
        "effective_env_mode": target_env_mode,
        "tier_selection": args.tier,
        "feature_filter": feature,
        "tiers": {},
        "total_tests_run": 0,
        "total_failures": 0,
        "total_errors": 0,
        "overall_status": "PENDING",
    }

    start_all = time.monotonic()
    exit_code = 0

    try:
        if args.mode == "live":
            env_root = os.environ.get(h.ENV_TARGET_ROOT, "").strip()
            if env_root:
                resolved_env_root = Path(env_root).resolve()
                if not (resolved_env_root / "code/rust/Cargo.toml").is_file():
                    raise h.TargetResolutionError(
                        f"Target repo missing code/rust/Cargo.toml: {resolved_env_root}"
                    )
            else:
                h.discover_repo_root(_SUITE_DIR)

        if args.mode == "self-test":
            st_suite, st_count = _discover_tier_suite("selftest", ("test_harness_self_check.py",), feature)
            st_res = _run_suite(st_suite, verbosity=args.verbose)
            st_res["status"] = "PASS" if st_res["passed"] else "FAIL"
            report["tiers"]["selftest"] = st_res
            report["total_tests_run"] += st_res["tests_run"]
            report["total_failures"] += st_res["failures"]
            report["total_errors"] += st_res["errors"]
            if st_count < 12 or st_res["tests_run"] < 12:
                st_res["status"] = "INSUFFICIENT_SELF_TESTS"
                exit_code = 2
            elif not st_res["passed"]:
                exit_code = 1

        for t_num in selected_tiers:
            t_key = f"tier{t_num}"
            t_suite, t_count = _discover_tier_suite(t_key, tier_globs[t_num], feature)
            if t_count == 0:
                report["tiers"][t_key] = {
                    "status": "EMPTY",
                    "tests_run": 0,
                    "failures": 0,
                    "errors": 0,
                    "skipped": 0,
                    "passed": True,
                }
                if args.verbose >= 1:
                    sys.stdout.write(f"[EMPTY] {t_key} has 0 matching tests (pre-M2/M3/M4).\n")
                continue
            t_res = _run_suite(t_suite, verbosity=args.verbose)
            t_res["status"] = "PASS" if t_res["passed"] else "FAIL"
            report["tiers"][t_key] = t_res
            report["total_tests_run"] += t_res["tests_run"]
            report["total_failures"] += t_res["failures"]
            report["total_errors"] += t_res["errors"]
            if not t_res["passed"] and exit_code == 0:
                exit_code = 1

        if args.mode == "self-test":
            live_root = h.discover_repo_root(_SUITE_DIR)
            pres = h.verify_preservation_baseline(live_root, fast_only=True)
            report["live_preservation"] = pres.to_dict()
            if not pres.valid:
                for mismatch in pres.mismatches:
                    sys.stderr.write(f"[PRESERVATION MISMATCH] {mismatch}\n")
                if exit_code == 0:
                    exit_code = 1
            diag = _run_live_diagnostic_probe(live_root)
            report["live_diagnostic"] = diag

        if args.mode == "live" and report["total_tests_run"] == 0:
            report["overall_status"] = "NO_TESTS_DISCOVERED"
            exit_code = 2
        elif exit_code == 2:
            report["overall_status"] = "ERROR"
        elif exit_code == 1 or report["total_failures"] > 0 or report["total_errors"] > 0:
            report["overall_status"] = "FAIL"
            exit_code = 1
        elif report["total_tests_run"] == 0 and args.mode == "fixture":
            report["overall_status"] = "EMPTY"
        else:
            report["overall_status"] = "PASS"

        report["duration_s"] = round(time.monotonic() - start_all, 3)

        if args.json_report is not None:
            _atomic_write_json(args.json_report, report)

        summary_line = (
            f"[e2e_rust_architecture] mode={args.mode} status={report['overall_status']} "
            f"tests_run={report['total_tests_run']} failures={report['total_failures']} "
            f"errors={report['total_errors']} duration_s={report['duration_s']}\n"
        )
        sys.stdout.write(summary_line)
        if args.mode == "self-test" and "live_diagnostic" in report:
            sys.stdout.write(
                f"[live_diagnostic] total_findings={report['live_diagnostic']['total_findings']} "
                f"counts={json.dumps(report['live_diagnostic']['counts'])}\n"
            )
    except h.TargetResolutionError as exc:
        report["overall_status"] = "ERROR"
        report["error"] = str(exc)
        report["duration_s"] = round(time.monotonic() - start_all, 3)
        if args.json_report is not None:
            _atomic_write_json(args.json_report, report)
        sys.stderr.write(f"error: {exc}\n")
        exit_code = 2
    finally:
        if old_env_mode is None:
            os.environ.pop(h.ENV_E2E_MODE, None)
        else:
            os.environ[h.ENV_E2E_MODE] = old_env_mode

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
