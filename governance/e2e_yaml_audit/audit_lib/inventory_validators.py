"""Validators for F1-F4 covering `code_inventory.yaml` enumeration, summaries, test counts, and complexity."""

from __future__ import annotations

import math
import os
from collections.abc import Sequence
from typing import Any

from audit_lib.claim_hygiene import validate_role_summary
from audit_lib.repo_discovery import BUILD_SKIP_DIRS

EXPECTED_CODE_FILE_COUNT = 5720
EXPECTED_CODE_DIR_COUNT = 517
CODE_EXTENSIONS = frozenset({".rs", ".py"})
TEST_TIER_KEYS: tuple[str, ...] = ("unit", "integration", "e2e", "mutation")
REQUIRED_TOP_LEVEL_KEYS: tuple[str, ...] = (
    "schema_version",
    "generated_at_utc",
    "root",
    "total_non_build_files",
    "total_directories",
    "extension_counts",
    "complexity_tools_used",
    "test_counting_methodology",
    "files",
)


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_strict_number(value: Any) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(float(value))
    )


def _is_non_empty_metadata(value: Any) -> bool:
    if isinstance(value, str):
        return bool(value.strip())
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        return math.isfinite(float(value))
    if isinstance(value, list):
        return any(_is_non_empty_metadata(item) for item in value)
    if isinstance(value, dict):
        return any(_is_non_empty_metadata(v) for v in value.values())
    return False


def validate_code_inventory_envelope(doc: Any) -> list[str]:
    """Validate top-level structure and required metadata keys of `code_inventory.yaml`."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return [f"code_inventory.yaml: top-level must be mapping, got {type(doc).__name__}"]

    for key in REQUIRED_TOP_LEVEL_KEYS:
        if key not in doc:
            errors.append(f"code_inventory.yaml: missing required top-level key '{key}'")

    if not (
        _is_non_empty_metadata(doc.get("dag_master_summary_ref"))
        or _is_non_empty_metadata(doc.get("dag_useful_data"))
    ):
        errors.append(
            "code_inventory.yaml: missing or empty 'dag_master_summary_ref' or 'dag_useful_data' integration section"
        )

    if doc.get("root") != "code":
        errors.append(f"code_inventory.yaml: root expected 'code', got {doc.get('root')!r}")

    if not isinstance(doc.get("schema_version"), str) or not doc["schema_version"].strip():
        errors.append("code_inventory.yaml: schema_version must be a non-empty string")
    if not isinstance(doc.get("generated_at_utc"), str) or not doc["generated_at_utc"].strip():
        errors.append("code_inventory.yaml: generated_at_utc must be a non-empty string")
    if not _is_non_empty_metadata(doc.get("complexity_tools_used")):
        errors.append("code_inventory.yaml: complexity_tools_used must be non-empty")
    if not _is_non_empty_metadata(doc.get("test_counting_methodology")):
        errors.append("code_inventory.yaml: test_counting_methodology must be non-empty")

    if not isinstance(doc.get("files"), list):
        errors.append("code_inventory.yaml: 'files' must be a list")

    return errors


def validate_inventory_enumeration(
    doc: dict[str, Any],
    actual_rel_paths: Sequence[str],
    actual_dir_count: int,
    *,
    expected_file_count: int = EXPECTED_CODE_FILE_COUNT,
    expected_dir_count: int = EXPECTED_CODE_DIR_COUNT,
) -> list[str]:
    """Validate F1 enumeration, counts, directory totals, POSIX paths, and final-suffix rules."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return ["inventory must be a mapping"]

    declared_files = doc.get("total_non_build_files")
    if not _is_strict_int(declared_files) or declared_files != expected_file_count:
        errors.append(
            f"total_non_build_files expected {expected_file_count}, got {declared_files!r}"
        )

    declared_dirs = doc.get("total_directories")
    if not _is_strict_int(declared_dirs) or declared_dirs != expected_dir_count:
        errors.append(
            f"total_directories expected {expected_dir_count}, got {declared_dirs!r}"
        )

    if actual_dir_count != expected_dir_count:
        errors.append(
            f"actual walked code/ dir count expected {expected_dir_count}, got {actual_dir_count}"
        )

    entries = doc.get("files")
    if not isinstance(entries, list):
        return [*errors, "'files' is not a list"]

    if len(entries) != expected_file_count:
        errors.append(f"len(files) expected {expected_file_count}, got {len(entries)}")

    seen_paths: set[str] = set()
    ext_tally: dict[str, int] = {}

    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"files[{idx}]: expected dict, got {type(entry).__name__}")
            continue
        rel_path = entry.get("rel_path")
        folder = entry.get("folder")
        filename = entry.get("filename")
        extension = entry.get("extension")

        if not isinstance(rel_path, str) or not rel_path:
            errors.append(f"files[{idx}]: missing/invalid rel_path {rel_path!r}")
            continue
        if "\\" in rel_path or rel_path.startswith("/") or (len(rel_path) >= 2 and rel_path[1] == ":"):
            errors.append(f"files[{idx}]: rel_path '{rel_path}' is not relative POSIX")
        if rel_path in seen_paths:
            errors.append(f"duplicate rel_path in code_inventory.yaml: '{rel_path}'")
        seen_paths.add(rel_path)

        parts = rel_path.split("/")
        bad_parts = [p for p in parts[:-1] if p in BUILD_SKIP_DIRS]
        if bad_parts:
            errors.append(f"build/cache segment {bad_parts} leaked into rel_path '{rel_path}'")

        expected_folder = "/".join(parts[:-1])
        expected_filename = parts[-1]
        if folder != expected_folder:
            errors.append(
                f"{rel_path}: folder expected {expected_folder!r}, got {folder!r}"
            )
        if filename != expected_filename:
            errors.append(
                f"{rel_path}: filename expected {expected_filename!r}, got {filename!r}"
            )

        expected_ext = os.path.splitext(expected_filename)[1]
        if extension != expected_ext:
            errors.append(
                f"{rel_path}: extension expected {expected_ext!r}, got {extension!r}"
            )
        ext_key = expected_ext if expected_ext else "<no_ext>"
        ext_tally[ext_key] = ext_tally.get(ext_key, 0) + 1

    actual_set = set(actual_rel_paths)
    if len(actual_set) != expected_file_count:
        errors.append(
            f"actual walked non-build file count expected {expected_file_count}, got {len(actual_set)}"
        )
    missing = sorted(actual_set - seen_paths)
    extra = sorted(seen_paths - actual_set)
    if missing:
        errors.append(f"missing {len(missing)} code/ files from inventory, sample: {missing[:5]}")
    if extra:
        errors.append(f"unexpected {len(extra)} extra files in inventory, sample: {extra[:5]}")

    declared_ext_counts = doc.get("extension_counts")
    if isinstance(declared_ext_counts, dict):
        normalized_declared: dict[str, int] = {}
        ext_type_bad = False
        for k, v in declared_ext_counts.items():
            if not isinstance(k, str):
                errors.append(f"extension_counts key must be str, got {k!r}")
                ext_type_bad = True
                continue
            if not _is_strict_int(v) or v < 0:
                errors.append(f"extension_counts[{k!r}] expected non-negative int, got {v!r}")
                ext_type_bad = True
                continue
            norm_k = "<no_ext>" if k in ("", "<no_ext>") else k
            if norm_k in normalized_declared:
                errors.append(f"extension_counts duplicate normalized key {norm_k!r}")
                ext_type_bad = True
                continue
            normalized_declared[norm_k] = v
        if not ext_type_bad and normalized_declared != ext_tally:
            errors.append(
                f"extension_counts mismatch: declared={normalized_declared} computed={ext_tally}"
            )
    else:
        errors.append("extension_counts missing or not a mapping")

    return errors


def validate_inventory_summaries(doc: dict[str, Any]) -> list[str]:
    """Validate F2 role_summary length (1..200) and claim hygiene across all entries."""
    entries = doc.get("files")
    if not isinstance(entries, list) or not entries:
        return ["code_inventory.yaml: 'files' missing or empty"]

    errors: list[str] = []
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"files[{idx}]: expected dict")
            continue
        ctx = entry.get("rel_path") or f"files[{idx}]"
        errors.extend(validate_role_summary(entry.get("role_summary"), context=str(ctx)))
    return errors


def validate_inventory_test_counts(doc: dict[str, Any]) -> list[str]:
    """Validate F3 4-tier test counts (`unit`, `integration`, `e2e`, `mutation`) across all entries."""
    entries = doc.get("files")
    if not isinstance(entries, list) or not entries:
        return ["code_inventory.yaml: 'files' missing or empty"]

    errors: list[str] = []
    expected_tiers = set(TEST_TIER_KEYS)
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"files[{idx}]: expected dict")
            continue
        ctx = entry.get("rel_path") or f"files[{idx}]"
        tests = entry.get("tests")
        if not isinstance(tests, dict):
            errors.append(f"{ctx}: 'tests' expected mapping, got {type(tests).__name__}")
            continue
        extra_keys = sorted(set(tests.keys()) - expected_tiers)
        if extra_keys:
            errors.append(f"{ctx}: unexpected extra test tier key(s): {extra_keys}")
        for tier in TEST_TIER_KEYS:
            if tier not in tests:
                errors.append(f"{ctx}: missing tests.{tier}")
                continue
            val = tests[tier]
            if not _is_strict_int(val) or val < 0:
                errors.append(f"{ctx}: tests.{tier} expected non-negative int, got {val!r}")
    return errors


def validate_inventory_complexity(
    doc: dict[str, Any],
    *,
    strict_method_sum: bool = False,
) -> list[str]:
    """Validate F4 complexity metrics on `.rs`/`.py` entries and non-code handling."""
    entries = doc.get("files")
    if not isinstance(entries, list) or not entries:
        return ["code_inventory.yaml: 'files' missing or empty"]

    errors: list[str] = []
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"files[{idx}]: expected dict")
            continue
        ctx = entry.get("rel_path") or f"files[{idx}]"
        ext = entry.get("extension")
        comp = entry.get("complexity")

        if ext in CODE_EXTENSIONS:
            if not isinstance(comp, dict):
                errors.append(f"{ctx}: code file ({ext}) missing complexity dict")
                continue
            tool = comp.get("tool")
            if not isinstance(tool, str) or not tool.strip():
                errors.append(f"{ctx}: complexity.tool must be non-empty string")

            for int_field in ("file_nloc", "total_ccn", "max_ccn"):
                v = comp.get(int_field)
                if not _is_strict_int(v) or v < 0:
                    errors.append(f"{ctx}: complexity.{int_field} invalid: {v!r}")

            avg_ccn = comp.get("avg_ccn")
            if not _is_strict_number(avg_ccn) or float(avg_ccn) < 0.0:
                errors.append(f"{ctx}: complexity.avg_ccn invalid: {avg_ccn!r}")

            methods = comp.get("methods")
            if not isinstance(methods, list):
                errors.append(f"{ctx}: complexity.methods must be a list for {ext}")
                continue

            method_ccn_sum = 0
            method_max_ccn = 0
            method_max_nloc = 0
            seen_methods: set[tuple[str, int, int]] = set()
            for midx, m in enumerate(methods):
                if not isinstance(m, dict):
                    errors.append(f"{ctx}: methods[{midx}] expected dict")
                    continue
                mname = m.get("name")
                if not isinstance(mname, str) or not mname.strip():
                    errors.append(f"{ctx}: methods[{midx}].name must be non-empty string")
                s_line = m.get("start_line")
                e_line = m.get("end_line")
                if (
                    isinstance(mname, str)
                    and mname.strip()
                    and _is_strict_int(s_line)
                    and _is_strict_int(e_line)
                ):
                    mkey = (mname, s_line, e_line)
                    if mkey in seen_methods:
                        errors.append(
                            f"{ctx}: duplicate method entry {mname!r} at lines {s_line}..{e_line}"
                        )
                    seen_methods.add(mkey)
                nloc = m.get("nloc")
                ccn = m.get("ccn")
                params = m.get("params")
                is_test = m.get("is_test")

                if not _is_strict_int(s_line) or s_line < 1:
                    errors.append(f"{ctx}: methods[{midx}].start_line invalid: {s_line!r}")
                if not _is_strict_int(e_line) or (_is_strict_int(s_line) and e_line < s_line):
                    errors.append(
                        f"{ctx}: methods[{midx}] inverted or invalid line range {s_line!r}..{e_line!r}"
                    )
                if not _is_strict_int(nloc) or nloc < 1:
                    errors.append(f"{ctx}: methods[{midx}].nloc invalid (must be >= 1): {nloc!r}")
                elif nloc > method_max_nloc:
                    method_max_nloc = nloc
                if not _is_strict_int(ccn) or ccn < 1:
                    errors.append(f"{ctx}: methods[{midx}].ccn must be >= 1, got {ccn!r}")
                else:
                    method_ccn_sum += ccn
                    method_max_ccn = max(method_max_ccn, ccn)
                if not _is_strict_int(params) or params < 0:
                    errors.append(f"{ctx}: methods[{midx}].params invalid: {params!r}")
                if not isinstance(is_test, bool):
                    errors.append(f"{ctx}: methods[{midx}].is_test must be bool, got {is_test!r}")

            if (
                _is_strict_int(comp.get("max_ccn"))
                and _is_strict_int(comp.get("total_ccn"))
                and comp["max_ccn"] > comp["total_ccn"]
            ):
                errors.append(
                    f"{ctx}: complexity.max_ccn={comp['max_ccn']} > total_ccn={comp['total_ccn']}"
                )

            if _is_strict_number(avg_ccn):
                if _is_strict_int(comp.get("max_ccn")) and float(avg_ccn) > float(comp["max_ccn"]) + 1e-6:
                    errors.append(
                        f"{ctx}: complexity.avg_ccn={avg_ccn} > max_ccn={comp['max_ccn']}"
                    )
                if _is_strict_int(comp.get("total_ccn")) and float(avg_ccn) > float(comp["total_ccn"]) + 1e-6:
                    errors.append(
                        f"{ctx}: complexity.avg_ccn={avg_ccn} > total_ccn={comp['total_ccn']}"
                    )

            if methods and _is_strict_int(comp.get("file_nloc")):
                if comp["file_nloc"] < 1:
                    errors.append(f"{ctx}: non-empty methods require file_nloc >= 1, got {comp['file_nloc']}")
                if comp["file_nloc"] < method_max_nloc:
                    errors.append(
                        f"{ctx}: complexity.file_nloc={comp['file_nloc']} < max(methods.nloc)={method_max_nloc}"
                    )

            if not methods and ext == ".rs":
                if _is_strict_int(comp.get("total_ccn")) and comp["total_ccn"] != 0:
                    errors.append(
                        f"{ctx}: 0-method .rs file must have total_ccn=0, got {comp['total_ccn']}"
                    )
                if _is_strict_int(comp.get("max_ccn")) and comp["max_ccn"] != 0:
                    errors.append(
                        f"{ctx}: 0-method .rs file must have max_ccn=0, got {comp['max_ccn']}"
                    )
                if _is_strict_number(avg_ccn) and float(avg_ccn) != 0.0:
                    errors.append(
                        f"{ctx}: 0-method .rs file must have avg_ccn=0.0, got {avg_ccn}"
                    )

            if methods and _is_strict_int(comp.get("total_ccn")):
                if strict_method_sum and comp["total_ccn"] != method_ccn_sum:
                    errors.append(
                        f"{ctx}: complexity.total_ccn={comp['total_ccn']} != sum(methods.ccn)={method_ccn_sum}"
                    )
                elif comp["total_ccn"] < method_ccn_sum:
                    errors.append(
                        f"{ctx}: complexity.total_ccn={comp['total_ccn']} < sum(methods.ccn)={method_ccn_sum}"
                    )
            if methods and _is_strict_int(comp.get("max_ccn")) and comp["max_ccn"] < method_max_ccn:
                errors.append(
                    f"{ctx}: complexity.max_ccn={comp['max_ccn']} < max(methods.ccn)={method_max_ccn}"
                )
            if methods and _is_strict_number(avg_ccn):
                min_expected_avg = method_ccn_sum / len(methods)
                if float(avg_ccn) + 1e-6 < min_expected_avg:
                    errors.append(
                        f"{ctx}: complexity.avg_ccn={avg_ccn} < mean(methods.ccn)={min_expected_avg:.4f}"
                    )
                if strict_method_sum and abs(float(avg_ccn) - min_expected_avg) > 1e-3:
                    errors.append(
                        f"{ctx}: complexity.avg_ccn={avg_ccn} != expected mean={min_expected_avg:.4f}"
                    )

            # Validate prod_* complexity fields when present
            p_tot = comp.get("prod_total_ccn")
            p_max = comp.get("prod_max_ccn")
            p_avg = comp.get("prod_avg_ccn")
            if p_tot is not None and (not _is_strict_int(p_tot) or p_tot < 0):
                errors.append(f"{ctx}: complexity.prod_total_ccn invalid: {p_tot!r}")
            if p_max is not None and (not _is_strict_int(p_max) or p_max < 0):
                errors.append(f"{ctx}: complexity.prod_max_ccn invalid: {p_max!r}")
            if p_avg is not None and (not _is_strict_number(p_avg) or float(p_avg) < 0.0):
                errors.append(f"{ctx}: complexity.prod_avg_ccn invalid: {p_avg!r}")
            if _is_strict_int(p_max) and _is_strict_int(p_tot) and p_max > p_tot:
                errors.append(f"{ctx}: prod_max_ccn={p_max} > prod_total_ccn={p_tot}")
            if _is_strict_int(p_tot) and _is_strict_int(comp.get("total_ccn")) and p_tot > comp["total_ccn"]:
                errors.append(f"{ctx}: prod_total_ccn={p_tot} > total_ccn={comp['total_ccn']}")
            if _is_strict_int(p_max) and _is_strict_int(comp.get("max_ccn")) and p_max > comp["max_ccn"]:
                errors.append(f"{ctx}: prod_max_ccn={p_max} > max_ccn={comp['max_ccn']}")
            if _is_strict_number(p_avg):
                if _is_strict_int(p_max) and float(p_avg) > float(p_max) + 1e-6:
                    errors.append(f"{ctx}: prod_avg_ccn={p_avg} > prod_max_ccn={p_max}")
                if _is_strict_int(p_tot) and float(p_avg) > float(p_tot) + 1e-6:
                    errors.append(f"{ctx}: prod_avg_ccn={p_avg} > prod_total_ccn={p_tot}")
            if ext == ".rs" and all(isinstance(m, dict) and _is_strict_int(m.get("ccn")) and isinstance(m.get("is_test"), bool) for m in methods):
                prod_methods = [m for m in methods if not m["is_test"]]
                exp_p_tot = sum(m["ccn"] for m in prod_methods)
                exp_p_max = max((m["ccn"] for m in prod_methods), default=0)
                exp_p_avg = (exp_p_tot / len(prod_methods)) if prod_methods else 0.0
                if _is_strict_int(p_tot) and p_tot != exp_p_tot:
                    errors.append(f"{ctx}: prod_total_ccn={p_tot} != sum(non-test methods.ccn)={exp_p_tot}")
                if _is_strict_int(p_max) and p_max != exp_p_max:
                    errors.append(f"{ctx}: prod_max_ccn={p_max} != max(non-test methods.ccn)={exp_p_max}")
                if _is_strict_number(p_avg):
                    if not prod_methods and float(p_avg) != 0.0:
                        errors.append(
                            f"{ctx}: 0-prod-method .rs file must have prod_avg_ccn=0.0, got {p_avg}"
                        )
                    elif prod_methods:
                        if float(p_avg) > float(exp_p_max) + 1e-6:
                            errors.append(
                                f"{ctx}: prod_avg_ccn={p_avg} > expected prod_max_ccn={exp_p_max}"
                            )
                        if float(p_avg) > float(exp_p_tot) + 1e-6:
                            errors.append(
                                f"{ctx}: prod_avg_ccn={p_avg} > expected prod_total_ccn={exp_p_tot}"
                            )
                        if float(p_avg) + 1e-3 < exp_p_avg:
                            errors.append(
                                f"{ctx}: prod_avg_ccn={p_avg} < mean(non-test methods.ccn)={exp_p_avg:.4f}"
                            )
                        if strict_method_sum and abs(float(p_avg) - exp_p_avg) > 1e-3:
                            errors.append(
                                f"{ctx}: prod_avg_ccn={p_avg} != expected mean(non-test methods.ccn)={exp_p_avg:.4f}"
                            )
        else:
            if comp is not None:
                errors.append(
                    f"{ctx}: non-code extension {ext!r} must have complexity=None, got {comp!r}"
                )
    return errors
