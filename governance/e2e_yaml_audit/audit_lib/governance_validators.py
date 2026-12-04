"""Validators for F6-F8 mirroring Rust `policy.rs`, `descriptor.rs`, `score.rs`, `verify.rs`, and `lib.rs`."""

from __future__ import annotations

import json
import os
import re
import sys
import tempfile
from collections.abc import Callable, Mapping, Sequence
from datetime import datetime
from pathlib import Path, PurePosixPath
from typing import Any

from audit_lib.repo_discovery import (
    BUILD_SKIP_DIRS,
    has_lean_sorry,
    mask_rust_cfg_test_blocks,
    strip_rust_comments_and_strings,
)
from audit_lib.yaml_fastload import (
    StructuredParseError,
    load_strict_json_object_file,
    load_structured_file,
    parse_structured_text,
    reject_non_finite_json,
    sha256_bytes,
)

REQUIRED_COMPANION_KEYS: tuple[str, ...] = (
    "schema_version",
    "artifact",
    "contract",
    "current_contract",
    "current_scoring",
    "contract_history",
    "scoring_history",
)

LEVEL_ORDER: tuple[str, ...] = ("L1", "L2", "L3", "L4", "L5")
GRADE_ORDER: tuple[str, ...] = ("E", "D", "C", "B", "A", "A+")
GATE_NAMES: tuple[str, ...] = ("G1", "G2", "G3", "G4", "G5")
VALID_PROFILES: frozenset[str] = frozenset(
    {"Exact", "Quantized", "Numerical", "Symbolic/Formal", "Non-Numeric"}
)
COLLISION_SUFFIXES: tuple[str, ...] = (".py", ".rs", ".lean")

# Pinned immutable commits for the PR #565 migration history audit.
# Shallow checkouts must fetch both commits explicitly to replay Tier 5 history checks:
#   git fetch origin 7b3d9e6962b3b1019ed32f3aaa056080eba6f86e 0dfe007a1a966c889953e37d950466f38e28b5f8
MIGRATION_BASELINE_COMMIT: str = "7b3d9e6962b3b1019ed32f3aaa056080eba6f86e"
MIGRATION_PRE_PR557_COMMIT: str = "0dfe007a1a966c889953e37d950466f38e28b5f8"

# Closed table of the 5 legacy Lean records whose raw_utf8 was altered by PR #557,
# pinned to their immutable pre-#557 paths and original declared history digests.
PR557_REPAIRED_LEAN_HISTORIES: dict[str, dict[str, Any]] = {
    "lean4/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.contract.score.yaml": {
        "pre_pr557_path": "lean4/Imported/CoordinateWiseAdditivity/gs003_coordinate_l1.contract.score.yaml",
        "contract_history": ("d7e3519715cbfdc989ffc7a7d11d6018d1120803bad6f05d87d721e9d79775e7",),
        "scoring_history": ("ca128d52d97531bd0e089609dcfedee44481d4bc4faa03518c6fe85643314a19",),
    },
    "lean4/Imported/CoordinateWiseAdditivity/PrimitiveDifference.contract.score.yaml": {
        "pre_pr557_path": "lean4/Imported/CoordinateWiseAdditivity/primitive_difference.contract.score.yaml",
        "contract_history": ("14243543f8e79c3252002523b97876eea9e30d4a82dd00522e63a72dcdf468bf",),
        "scoring_history": ("9da6b4c4b57a8b41ce25172128584cc7b904f3bb911b3464bd036755832ab98a",),
    },
    "lean4/Imported/L1ObstructionFramework/LpCochains.contract.score.yaml": {
        "pre_pr557_path": "lean4/Imported/L1ObstructionFramework/lp_cochains.contract.score.yaml",
        "contract_history": ("685dbfc6d92dbef9952ff7223246e43f815b7a0741b832770959bcf1ad99cb9c",),
        "scoring_history": ("58a63ca20ab7190ea666742a034f34ca3e625b23d1e5cd484960e8a19ff2e807",),
    },
    "lean4/Imported/L1ObstructionFramework/LpGeneralCertificate.contract.score.yaml": {
        "pre_pr557_path": "lean4/Imported/L1ObstructionFramework/lp_general_certificate.contract.score.yaml",
        "contract_history": ("e3213f25cea9890e6930ce99a6a304b56c5f399708982f4208e71907753ad376",),
        "scoring_history": ("ea4414b14af18688154824c342fb31e44dc2bb8da144f0154d0300a4f33a6b37",),
    },
    "lean4/Tfqm/regge_wdw_core.contract.score.yaml": {
        "pre_pr557_path": "lean4/tfqm/regge_wdw_core.contract.score.yaml",
        "contract_history": ("b00f7eab78a4b04b8e37a13c1d0eab5535145fe9d98932e5c971b588685d107b",),
        "scoring_history": ("26231b9fafd89b446e36ef379af2fb163dc5dbe1a5ab56f39345b62b02cebe4c",),
    },
}


def g5_ccn_ceiling(max_ccn: int) -> str:
    """Return SCORING.md §3.5 G5 ceiling grade for a given cyclomatic complexity."""
    if max_ccn >= 51:
        return "E"
    if max_ccn >= 21:
        return "D"
    if max_ccn >= 16:
        return "C"
    if max_ccn >= 11:
        return "B"
    return "A+"

SCORE_TOKEN_RE = re.compile(r"^L[1-5](E|D|C|B|A\+?)$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_RUST_FLOAT_TYPE_RE = re.compile(r"\b(?:f32|f64)\b")

PINNED_BOILERPLATE_GLOB = "code/rust/**/build.rs"
PINNED_BOILERPLATE_SHA256 = "1de89c670397df868c84f607922b9c4767b66a376c48f251070f117eb862fd13"


def _grade_rank(grade: str) -> int:
    return GRADE_ORDER.index(grade)


def _level_rank(level: str) -> int:
    return LEVEL_ORDER.index(level)


def _json_strict_equal(a: Any, b: Any) -> bool:
    """Compare parsed JSON/YAML structures without Python's `True == 1` / `False == 0` coercion."""
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, dict) and isinstance(b, dict):
        if a.keys() != b.keys():
            return False
        return all(_json_strict_equal(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            return False
        return all(_json_strict_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return type(a) is type(b) and a == b
    return type(a) is type(b) and a == b


def canonical_rust_record_path(source_rel: str) -> str | None:
    """Mirror `policy.rs::canonical_rust_record_path` for `code/rust/...`."""
    norm = source_rel.replace("\\", "/")
    prefix = "code/rust/"
    if not norm.startswith(prefix):
        return None
    sub = norm[len(prefix) :]
    if not sub:
        return None
    return f"governance/rust/records/{sub}/record.contract.score.yaml"


def legacy_sibling_companion_path(
    source_rel: str,
    sibling_exists: Callable[[str], bool],
) -> str:
    """Mirror `policy.rs::companion_path` collision-disambiguated naming."""
    norm = source_rel.replace("\\", "/")
    p = PurePosixPath(norm)
    parent = "" if str(p.parent) == "." else str(p.parent)
    stem = p.stem
    ext = p.suffix
    has_collision = any(
        sibling_exists(f"{parent}/{stem}{other}" if parent else f"{stem}{other}")
        for other in COLLISION_SUFFIXES
        if other != ext
    )
    filename = f"{p.name}.contract.score.yaml" if has_collision else f"{stem}.contract.score.yaml"
    return f"{parent}/{filename}" if parent else filename


def _placement_inverse() -> dict[str, str]:
    """Map a placed ``fm/lean`` path back to the ``lean4`` path its governance record uses."""
    cached = getattr(_placement_inverse, "value", None)
    if cached is not None:
        return cached
    ledger = Path(__file__).resolve().parents[3] / "dag" / "lean4_fm_placement.tsv"
    inverse: dict[str, str] = {}
    if ledger.is_file():
        for line in ledger.read_text(encoding="utf-8").splitlines()[1:]:
            parts = line.split("\t")
            if len(parts) < 4:
                continue
            source, dest, _blob, disposition = parts[:4]
            if disposition in {
                "moved",
                "already_at_destination",
                "companion_moved",
                "already_relocated_before_this_move",
            }:
                inverse.setdefault(dest, source)
    _placement_inverse.value = inverse  # type: ignore[attr-defined]
    return inverse


def _record_kept_for_moved_source(old_source: str) -> str | None:
    relative = old_source.removeprefix("lean4/")
    if not relative or relative == old_source:
        return None
    path = PurePosixPath(relative)
    parent = "" if str(path.parent) == "." else str(path.parent)
    names = (f"{path.name}.contract.score.yaml", f"{path.stem}.contract.score.yaml")
    found = []
    root = Path(__file__).resolve().parents[3]
    for name in names:
        record = f"governance/lean4/{parent}/{name}" if parent else f"governance/lean4/{name}"
        if (root / record).is_file():
            found.append(record)
    if not found:
        return None
    return found[0]


def canonical_lean_record_path(
    source_rel: str,
    sibling_exists: Callable[[str], bool],
) -> str | None:
    """Governance companion for a ``lean4`` source or for a source this placement moved."""
    norm = source_rel.replace("\\", "/")
    if norm.startswith("fm/lean/"):
        former = _placement_inverse().get(norm)
        if former is None:
            return None
        return _record_kept_for_moved_source(former)
    prefix = "lean4/"
    if not norm.startswith(prefix):
        return None
    sub = norm[len(prefix) :]
    if not sub:
        return None
    rel_companion = legacy_sibling_companion_path(sub, lambda c: sibling_exists(f"lean4/{c}"))
    return f"governance/lean4/{rel_companion}"


def resolve_companion_path(
    source_rel: str,
    exists: Callable[[str], bool],
) -> tuple[str, str | None]:
    """Mirror `policy.rs::resolve_companion` returning `(status, path)`.

    Status is `'canonical'`, `'legacy'`, `'missing'`, or `'conflict'`.
    """
    legacy = legacy_sibling_companion_path(source_rel, exists)
    canon = canonical_rust_record_path(source_rel) or canonical_lean_record_path(source_rel, exists)
    legacy_exists = exists(legacy)
    canon_exists = bool(canon and exists(canon))
    if canon_exists and legacy_exists:
        return "conflict", canon
    if canon_exists and canon is not None:
        return "canonical", canon
    if legacy_exists:
        return "legacy", legacy
    return "missing", canon or legacy


def validate_companion_document(
    doc: Any,
    companion_path: str,
    *,
    require_all_history_hashes: bool = True,
    require_json_raw_utf8: bool = True,
    require_tail_pointers: bool = True,
    source_rel: str | None = None,
    source_is_outer_json: bool | None = None,
) -> list[str]:
    """Validate `tfqm.contract-score.v1` envelope, pointers, and SHA-256 history integrity."""
    errors: list[str] = []
    if source_is_outer_json is False:
        errors.append(
            f"{companion_path}: companion file must be outer JSON object (starting with '{{'), not outer YAML"
        )
    if not isinstance(doc, dict):
        return [*errors, f"{companion_path}: expected JSON object, got {type(doc).__name__}"]

    for key in REQUIRED_COMPANION_KEYS:
        if key not in doc:
            errors.append(f"{companion_path}: missing required top-level key '{key}'")

    if doc.get("schema_version") != "tfqm.contract-score.v1":
        errors.append(
            f"{companion_path}: schema_version expected 'tfqm.contract-score.v1', got {doc.get('schema_version')!r}"
        )

    if source_rel is not None and doc.get("artifact") != source_rel:
        errors.append(
            f"{companion_path}: top-level 'artifact' expected {source_rel!r}, got {doc.get('artifact')!r}"
        )

    if errors:
        return errors

    for hist_key, ptr_key in (("contract_history", "current_contract"), ("scoring_history", "current_scoring")):
        entries = doc.get(hist_key)
        ptr = doc.get(ptr_key)
        if not isinstance(entries, list) or not entries:
            errors.append(f"{companion_path}: {hist_key} missing or empty")
            continue
        if not isinstance(ptr, str) or not SHA256_RE.match(ptr):
            errors.append(f"{companion_path}: {ptr_key} must be 64-hex sha256, got {ptr!r}")

        if require_tail_pointers and isinstance(entries[-1], dict):
            tail_sha = entries[-1].get("sha256")
            if isinstance(ptr, str) and ptr != tail_sha:
                errors.append(
                    f"{companion_path}: {ptr_key}={ptr!r} must match tail {hist_key}[-1].sha256={tail_sha!r}"
                )

        matched_entry: dict[str, Any] | None = None
        for idx, entry in enumerate(entries):
            if not isinstance(entry, dict):
                errors.append(f"{companion_path}: {hist_key}[{idx}] must be dict")
                continue
            raw_utf8 = entry.get("raw_utf8")
            sha = entry.get("sha256")
            byte_len = entry.get("bytes")
            rec = entry.get("record")

            if not isinstance(raw_utf8, str):
                errors.append(f"{companion_path}: {hist_key}[{idx}].raw_utf8 must be str")
                continue
            if not isinstance(sha, str) or not SHA256_RE.match(sha):
                errors.append(f"{companion_path}: {hist_key}[{idx}].sha256 invalid: {sha!r}")
                continue
            if not isinstance(byte_len, int) or isinstance(byte_len, bool):
                errors.append(f"{companion_path}: {hist_key}[{idx}].bytes must be int, got {byte_len!r}")

            is_current = sha == ptr
            if require_all_history_hashes or is_current:
                raw_b = raw_utf8.encode("utf-8")
                actual_sha = sha256_bytes(raw_b)
                if actual_sha != sha:
                    errors.append(
                        f"{companion_path}: {hist_key}[{idx}] sha256 mismatch: recorded={sha} actual={actual_sha}"
                    )
                if isinstance(byte_len, int) and not isinstance(byte_len, bool) and byte_len != len(raw_b):
                    errors.append(
                        f"{companion_path}: {hist_key}[{idx}] bytes mismatch: recorded={byte_len} actual={len(raw_b)}"
                    )
                if is_current and require_json_raw_utf8:
                    stripped = raw_utf8.lstrip()
                    if not stripped.startswith("{"):
                        errors.append(
                            f"{companion_path}: {hist_key}[{idx}].raw_utf8 is not JSON (legacy YAML not permitted here)"
                        )
                    else:
                        try:
                            parsed = json.loads(stripped, parse_constant=reject_non_finite_json)
                        except (json.JSONDecodeError, ValueError) as exc:
                            errors.append(
                                f"{companion_path}: {hist_key}[{idx}] unparseable JSON raw_utf8: {exc}"
                            )
                        else:
                            if not _json_strict_equal(parsed, rec):
                                errors.append(
                                    f"{companion_path}: {hist_key}[{idx}].record differs from parsed raw_utf8"
                                )
                else:
                    try:
                        parsed = parse_structured_text(raw_utf8, source_name=f"{companion_path}:{hist_key}[{idx}]")
                        if not _json_strict_equal(parsed, rec):
                            errors.append(
                                f"{companion_path}: {hist_key}[{idx}].record differs from parsed raw_utf8"
                            )
                    except StructuredParseError as exc:
                        errors.append(f"{companion_path}: {hist_key}[{idx}] unparseable raw_utf8: {exc}")

            if is_current:
                matched_entry = entry

        if matched_entry is None:
            errors.append(f"{companion_path}: {ptr_key}={ptr!r} not found in {hist_key}")
        elif hist_key == "contract_history" and not _json_strict_equal(
            matched_entry.get("record"), doc.get("contract")
        ):
            errors.append(
                f"{companion_path}: top-level 'contract' differs from {hist_key}[{ptr_key}].record"
            )

    return errors


def _current_history_entry(doc: dict[str, Any], hist_key: str, ptr_key: str) -> dict[str, Any] | None:
    ptr = doc.get(ptr_key)
    entries = doc.get(hist_key)
    if not isinstance(ptr, str) or not isinstance(entries, list):
        return None
    for entry in entries:
        if isinstance(entry, dict) and entry.get("sha256") == ptr:
            return entry
    return None


def validate_score_v2(
    score_obj: Any,
    expected_rel: str,
    expected_sha256: str | None,
    expected_language: str | None,
    *,
    require_complete: bool = True,
) -> list[str]:
    """Validate a `2.0.0` score record against `score.rs` + `verify.rs` + `SCORING.md`."""
    errors: list[str] = []
    if not isinstance(score_obj, dict):
        return [f"{expected_rel}: score record must be dict, got {type(score_obj).__name__}"]

    if score_obj.get("schema_version") != "2.0.0":
        errors.append(
            f"{expected_rel}: score.schema_version expected '2.0.0', got {score_obj.get('schema_version')!r}"
        )

    art = score_obj.get("artifact")
    if not isinstance(art, dict):
        errors.append(f"{expected_rel}: score.artifact must be dict")
    else:
        if art.get("path") != expected_rel:
            errors.append(f"{expected_rel}: score.artifact.path expected {expected_rel!r}, got {art.get('path')!r}")
        if expected_sha256 is not None and art.get("sha256") != expected_sha256:
            errors.append(
                f"{expected_rel}: score.artifact.sha256 stale: expected {expected_sha256}, got {art.get('sha256')!r}"
            )
        if expected_language is not None and art.get("language") != expected_language:
            errors.append(
                f"{expected_rel}: score.artifact.language expected {expected_language!r}, got {art.get('language')!r}"
            )

    level = score_obj.get("level")
    if level not in LEVEL_ORDER:
        errors.append(f"{expected_rel}: invalid level {level!r}")

    profile = score_obj.get("profile")
    if profile not in VALID_PROFILES:
        errors.append(f"{expected_rel}: invalid profile {profile!r}")

    eval_ts = score_obj.get("evaluation_timestamp")
    if not isinstance(eval_ts, str) or not eval_ts.strip():
        errors.append(f"{expected_rel}: missing or empty evaluation_timestamp")
    else:
        ts_norm = eval_ts[:-1] + "+00:00" if eval_ts.endswith("Z") else eval_ts
        try:
            datetime.fromisoformat(ts_norm)
        except ValueError:
            errors.append(f"{expected_rel}: invalid ISO-8601 evaluation_timestamp {eval_ts!r}")

    is_complete = score_obj.get("is_complete")
    if type(is_complete) is not bool:
        errors.append(f"{expected_rel}: is_complete must be bool, got {is_complete!r}")

    gates = score_obj.get("gates")
    if not isinstance(gates, dict):
        errors.append(f"{expected_rel}: gates must be dict")
        return errors

    assessed: list[str] = []
    unassessed: list[str] = []
    for gname in GATE_NAMES:
        if gname not in gates:
            errors.append(f"{expected_rel}: missing gate '{gname}'")
            continue
        gv = gates[gname]
        if gv is None:
            unassessed.append(gname)
        elif gv in GRADE_ORDER:
            assessed.append(gv)
        else:
            errors.append(f"{expected_rel}: gate {gname} invalid grade {gv!r}")

    grade_ceiling = score_obj.get("grade_ceiling")
    if grade_ceiling is not None:
        if grade_ceiling not in GRADE_ORDER:
            errors.append(f"{expected_rel}: invalid grade_ceiling {grade_ceiling!r}")
        elif assessed:
            expected_ceiling = min(assessed, key=_grade_rank)
            if grade_ceiling != expected_ceiling:
                errors.append(
                    f"{expected_rel}: grade_ceiling={grade_ceiling!r} expected min(assessed)={expected_ceiling!r}"
                )

    comp_grade = score_obj.get("composite_grade")
    if comp_grade is not None and comp_grade not in GRADE_ORDER:
        errors.append(f"{expected_rel}: invalid composite_grade {comp_grade!r}")

    token = score_obj.get("score_token")
    if token is not None and (not isinstance(token, str) or not SCORE_TOKEN_RE.match(token)):
        errors.append(f"{expected_rel}: invalid score_token {token!r}")

    if unassessed:
        if is_complete is True:
            errors.append(
                f"{expected_rel}: is_complete=true is invalid when gates {unassessed} are unassessed"
            )
        has_known_e = "E" in assessed
        if has_known_e:
            if comp_grade is not None or token is not None:
                if comp_grade != "E":
                    errors.append(
                        f"{expected_rel}: unassessed gates {unassessed} with known 'E' only permit composite_grade='E' or null, got {comp_grade!r}"
                    )
                expected_tok = f"{level}E" if isinstance(level, str) and level in LEVEL_ORDER else None
                if expected_tok is not None and token != expected_tok:
                    errors.append(
                        f"{expected_rel}: unassessed gates {unassessed} with known 'E' require score_token={expected_tok!r} when set, got {token!r}"
                    )
        elif comp_grade is not None or token is not None:
            errors.append(
                f"{expected_rel}: unassessed gates {unassessed} forbid non-null composite_grade/score_token"
            )
        if require_complete:
            errors.append(f"{expected_rel}: score is incomplete (unassessed gates: {unassessed})")
    else:
        if len(assessed) == 5:
            min_grade = min(assessed, key=_grade_rank)
            if comp_grade != min_grade:
                errors.append(
                    f"{expected_rel}: composite_grade={comp_grade!r} violates min(G1..G5)={min_grade!r}"
                )
            if isinstance(level, str) and level in LEVEL_ORDER:
                expected_tok = f"{level}{min_grade}"
                if token != expected_tok:
                    errors.append(
                        f"{expected_rel}: score_token={token!r} expected {expected_tok!r}"
                    )
            if is_complete is False:
                errors.append(
                    f"{expected_rel}: is_complete=false is invalid when all 5 gates are assessed"
                )
        if is_complete is not True and require_complete:
            errors.append(f"{expected_rel}: is_complete expected True, got {is_complete!r}")

    evidence = score_obj.get("evidence")
    if evidence is not None:
        if not isinstance(evidence, list):
            errors.append(f"{expected_rel}: evidence must be list when present")
        else:
            for eidx, ev in enumerate(evidence):
                if not isinstance(ev, dict) or not isinstance(ev.get("path"), str):
                    errors.append(f"{expected_rel}: evidence[{eidx}] missing path")
                elif not isinstance(ev.get("sha256"), str) or not SHA256_RE.match(ev["sha256"]):
                    errors.append(f"{expected_rel}: evidence[{eidx}] invalid sha256 {ev.get('sha256')!r}")

    return errors


def _is_pinned_boilerplate(source_rel: str, source_sha256: str, policy: dict[str, Any]) -> bool:
    norm = source_rel.replace("\\", "/")
    for pin in policy.get("pinned_boilerplate", ()):
        glob_pat = pin.get("glob")
        pin_sha = pin.get("sha256")
        if not isinstance(glob_pat, str) or not isinstance(pin_sha, str):
            continue
        if glob_pat == "code/rust/**/build.rs":
            if norm.startswith("code/rust/") and norm.endswith("/build.rs") and source_sha256 == pin_sha:
                return True
        elif PurePosixPath(norm).match(glob_pat) and source_sha256 == pin_sha:
            return True
    return False


def verify_source_governance(
    source_rel: str,
    source_sha256: str,
    language: str,
    companion_doc: Any | None,
    companion_path: str,
    policy: dict[str, Any],
    baseline: dict[str, Any],
    *,
    allow_legacy_grandfathered: bool = True,
    conflict_paths: Sequence[str] = (),
) -> tuple[str, list[str]]:
    """Mirror `lib.rs::verify_file` + `make_contract.py` history/schema checks."""
    if conflict_paths:
        return "Fail", [f"{source_rel}: dual-location companion Conflict: {list(conflict_paths)}"]

    def _check_exempt_v2_score() -> list[str]:
        if not isinstance(companion_doc, dict):
            return []
        se = _current_history_entry(companion_doc, "scoring_history", "current_scoring")
        rec = se.get("record") if isinstance(se, dict) else None
        if isinstance(rec, dict) and rec.get("schema_version") == "2.0.0":
            return validate_score_v2(
                rec,
                source_rel,
                None,
                language,
                require_complete=False,
            )
        return []

    baseline_entries = baseline.get("entries", {})
    base_rec = baseline_entries.get(source_rel)
    if (
        isinstance(base_rec, dict)
        and base_rec.get("sha256") == source_sha256
        and allow_legacy_grandfathered
    ):
        exempt_errs = _check_exempt_v2_score()
        if exempt_errs:
            return "Fail", exempt_errs
        return "Grandfathered", []

    if _is_pinned_boilerplate(source_rel, source_sha256, policy):
        exempt_errs = _check_exempt_v2_score()
        if exempt_errs:
            return "Fail", exempt_errs
        return "Boilerplate", []

    if companion_doc is None:
        return "Fail", [f"{source_rel}: missing companion at {companion_path}"]

    doc_errors = validate_companion_document(
        companion_doc,
        companion_path,
        require_all_history_hashes=True,
        require_json_raw_utf8=True,
        require_tail_pointers=True,
        source_rel=source_rel,
    )
    if doc_errors:
        return "Fail", doc_errors

    contract_obj = companion_doc.get("contract")
    if not isinstance(contract_obj, dict):
        return "Fail", [f"{companion_path}: contract must be dict"]
    c_art = contract_obj.get("artifact")
    if isinstance(c_art, dict):
        c_path = c_art.get("path") if isinstance(c_art.get("path"), str) else None
        c_sha = c_art.get("sha256") if isinstance(c_art.get("sha256"), str) else None
    else:
        c_path = contract_obj.get("subject") if isinstance(contract_obj.get("subject"), str) else None
        c_sha = contract_obj.get("source_sha256") if isinstance(contract_obj.get("source_sha256"), str) else None
    binding_errors: list[str] = []
    if c_path != source_rel:
        binding_errors.append(f"{companion_path}: contract path expected {source_rel!r}, got {c_path!r}")
    if c_sha != source_sha256:
        binding_errors.append(f"{companion_path}: contract sha256 stale: expected {source_sha256}, got {c_sha!r}")

    score_entry = _current_history_entry(companion_doc, "scoring_history", "current_scoring")
    score_obj = score_entry.get("record") if score_entry else None
    score_errors = validate_score_v2(
        score_obj,
        source_rel,
        source_sha256,
        language,
        require_complete=True,
    )
    all_errors = binding_errors + score_errors
    if all_errors or not isinstance(score_obj, dict):
        return "Fail", all_errors

    level = score_obj["level"]
    grade = score_obj["composite_grade"]

    floor_cfg = policy.get("floor", {})
    min_level = floor_cfg.get("min_level", "L4")
    min_grade = floor_cfg.get("min_grade", "D")

    support_exc = policy.get("support_exceptions", {}).get(source_rel)
    if isinstance(support_exc, dict) and support_exc.get("sha256") == source_sha256:
        min_level = "L1"
        if _grade_rank(min_grade) < _grade_rank("D"):
            min_grade = "D"

    if _level_rank(level) < _level_rank(min_level) or _grade_rank(grade) < _grade_rank(min_grade):
        return "Fail", [
            f"{companion_path}: score {score_obj.get('score_token')} below floor min_level={min_level}, min_grade={min_grade}"
        ]

    return "Pass", []


def validate_companion_file(
    path: Path,
    companion_path: str | None = None,
    *,
    reject_bom: bool = False,
    **kwargs: Any,
) -> list[str]:
    """Load a companion file strictly as an outer JSON object and validate its document."""
    label = companion_path or str(path)
    try:
        doc = load_strict_json_object_file(path, reject_bom=reject_bom)
    except StructuredParseError as exc:
        return [str(exc)]
    return validate_companion_document(doc, label, source_is_outer_json=True, **kwargs)


def find_stray_rust_record_files(repo_root: Path) -> list[str]:
    """Find unexpected stray files or non-source score records inside `governance/rust/records/`."""
    records_root = repo_root / "governance/rust/records"
    if not records_root.is_dir():
        return []
    strays: list[str] = []
    for dirpath, dirnames, filenames in os.walk(records_root):
        dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
        cur = Path(dirpath)
        for fn in sorted(filenames):
            fp = cur / fn
            rel = fp.relative_to(repo_root).as_posix()
            if fn not in ("record.contract.score.yaml", "record.doc.yaml"):
                strays.append(f"{rel}: unexpected stray file in governance/rust/records/")
            else:
                parent_rel = cur.relative_to(records_root).as_posix()
                is_expected_parent = (
                    parent_rel.endswith((".rs", ".py", "/Cargo.toml"))
                    or parent_rel == "Cargo.toml"
                )
                if not is_expected_parent:
                    label = "non-source score record" if fn == "record.contract.score.yaml" else "non-source doc record"
                    strays.append(
                        f"{rel}: unexpected {label} (parent={parent_rel!r})"
                    )
                elif parent_rel == "Cargo.toml" or parent_rel.endswith("/Cargo.toml"):
                    cargo_src = repo_root / "code/rust" / parent_rel
                    if not cargo_src.is_file():
                        strays.append(
                            f"{rel}: Cargo.toml record missing subject on disk at {cargo_src.relative_to(repo_root).as_posix()}"
                        )
    return sorted(strays)


def find_stray_lean_record_files(repo_root: Path) -> list[str]:
    """Find files in `governance/lean4/` outside the contract and Lean documentation formats."""
    gov_lean_root = repo_root / "governance/lean4"
    if not gov_lean_root.is_dir():
        return []
    strays: list[str] = []
    for dirpath, dirnames, filenames in os.walk(gov_lean_root):
        dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
        cur = Path(dirpath)
        for fn in sorted(filenames):
            if not fn.endswith((".contract.score.yaml", ".lean.doc.yaml")):
                strays.append((cur / fn).relative_to(repo_root).as_posix())
    return sorted(strays)


def find_stray_score_yamls(repo_root: Path) -> list[str]:
    """Find any `*.contract.score.yaml` remaining inside `code/` or `lean4/`."""
    strays: list[str] = []
    for sub in ("code", "lean4"):
        base = repo_root / sub
        if not base.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
            for fn in sorted(filenames):
                if fn.endswith(".contract.score.yaml"):
                    strays.append((Path(dirpath) / fn).relative_to(repo_root).as_posix())
    return sorted(strays)


def verify_domain_yamls_in_code(repo_root: Path) -> tuple[int, list[str]]:
    """Verify all `.yaml`/`.yml` domain files in `code/` parse cleanly and contain no score contracts."""
    code_root = repo_root / "code"
    if not code_root.is_dir():
        return 0, ["missing code/ directory"]
    yaml_paths: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(code_root):
        dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
        for fn in sorted(filenames):
            if fn.endswith((".yaml", ".yml")):
                yaml_paths.append(Path(dirpath) / fn)

    errors: list[str] = []
    for yp in yaml_paths:
        rel = yp.relative_to(repo_root).as_posix()
        if yp.name.endswith(".contract.score.yaml"):
            errors.append(f"{rel}: stray score contract YAML inside code/")
            continue
        if yp.name.endswith(".doc.yaml"):
            errors.append(f"{rel}: stray doc YAML inside code/")
            continue
        try:
            load_structured_file(yp, reject_bom=False)
        except StructuredParseError as exc:
            errors.append(f"{rel}: failed YAML parse: {exc}")
    return len(yaml_paths), errors


def verify_lean_doc_yamls(
    doc_yamls: Sequence[str],
    lean_files: Sequence[str],
) -> tuple[int, list[str], list[str]]:
    """Partition `*.lean.doc.yaml` into `(total, matched_to_lean, orphan_docs)`."""
    lean_set = {p.lower(): p for p in lean_files}
    placed_sources = {source.lower() for source in _placement_inverse().values()}
    matched: list[str] = []
    orphans: list[str] = []
    for doc_rel in sorted(doc_yamls):
        stem_lean = doc_rel.removeprefix("governance/").removesuffix(".doc.yaml")
        key = stem_lean.lower()
        if key in lean_set or key in placed_sources:
            matched.append(doc_rel)
        else:
            orphans.append(doc_rel)
    return len(doc_yamls), matched, orphans


def check_g5_complexity_ceiling(
    score_obj: dict[str, Any],
    effective_max_ccn: int,
    source_rel: str,
) -> list[str]:
    """Verify `gates.G5` respects `SCORING.md §3.5` ceiling on `effective_max_ccn`."""
    errors: list[str] = []
    g5 = (score_obj.get("gates") or {}).get("G5")
    cap = g5_ccn_ceiling(effective_max_ccn)
    if g5 is not None and g5 in GRADE_ORDER and _grade_rank(g5) > _grade_rank(cap):
        errors.append(
            f"{source_rel}: G5={g5!r} violates SCORING.md §3.5 ceiling {cap!r} for max_ccn={effective_max_ccn}"
        )
    return errors


def check_history_prefix_immutable(
    baseline_doc: dict[str, Any],
    current_doc: dict[str, Any],
    companion_path: str,
) -> list[str]:
    """Verify `contract_history` and `scoring_history` preserve the baseline prefix byte/value-identical."""
    errors: list[str] = []
    for hist_key in ("contract_history", "scoring_history"):
        base_entries = baseline_doc.get(hist_key)
        cur_entries = current_doc.get(hist_key)
        if not isinstance(base_entries, list) or not isinstance(cur_entries, list):
            errors.append(f"{companion_path}: {hist_key} missing list")
            continue
        if len(cur_entries) < len(base_entries):
            errors.append(
                f"{companion_path}: {hist_key} truncated ({len(cur_entries)} < {len(base_entries)})"
            )
            continue
        for idx, base_item in enumerate(base_entries):
            if not _json_strict_equal(cur_entries[idx], base_item):
                errors.append(
                    f"{companion_path}: {hist_key}[{idx}] mutated relative to baseline"
                )
    return errors


def check_repaired_history_prefix(
    baseline_doc: dict[str, Any],
    current_doc: dict[str, Any],
    companion_path: str,
    *,
    baseline_rel: str,
    recovered_baseline_doc: dict[str, Any] | None = None,
) -> list[str]:
    """Verify a PR-#557-repaired companion keeps its exact recovered historical prefix."""
    spec = PR557_REPAIRED_LEAN_HISTORIES.get(baseline_rel)
    if spec is None:
        return [
            f"{companion_path}: unexpected baseline repair exception for unlisted path {baseline_rel!r}"
        ]

    errors = validate_companion_document(
        current_doc,
        companion_path,
        require_all_history_hashes=True,
        require_json_raw_utf8=True,
        require_tail_pointers=True,
        source_is_outer_json=True,
    )

    for hist_key in ("contract_history", "scoring_history"):
        expected_shas: tuple[str, ...] = spec[hist_key]
        base_entries = baseline_doc.get(hist_key)
        base_shas = (
            [e.get("sha256") for e in base_entries if isinstance(e, dict)]
            if isinstance(base_entries, list)
            else []
        )
        if base_shas != list(expected_shas):
            errors.append(
                f"{companion_path}: baseline {hist_key} digests {base_shas!r} != pinned {list(expected_shas)!r}"
            )

        cur_entries = current_doc.get(hist_key)
        if not isinstance(cur_entries, list):
            errors.append(f"{companion_path}: {hist_key} missing list")
            continue
        if len(cur_entries) < len(expected_shas):
            errors.append(
                f"{companion_path}: repaired {hist_key} truncated ({len(cur_entries)} < {len(expected_shas)})"
            )
            continue

        cur_prefix_shas = [
            e.get("sha256") if isinstance(e, dict) else None for e in cur_entries[: len(expected_shas)]
        ]
        if cur_prefix_shas != list(expected_shas):
            errors.append(
                f"{companion_path}: repaired {hist_key} prefix digests {cur_prefix_shas!r} != expected {list(expected_shas)!r}"
            )
            continue

        for idx, exp_sha in enumerate(expected_shas):
            entry = cur_entries[idx]
            raw_utf8 = entry.get("raw_utf8") if isinstance(entry, dict) else None
            if not isinstance(raw_utf8, str) or sha256_bytes(raw_utf8.encode("utf-8")) != exp_sha:
                errors.append(
                    f"{companion_path}: repaired {hist_key}[{idx}] raw_utf8 fails digest {exp_sha}"
                )

    if recovered_baseline_doc is not None:
        errors.extend(
            check_history_prefix_immutable(recovered_baseline_doc, current_doc, companion_path)
        )
    return errors


def find_governance_check_binary(
    repo_root: Path,
    *,
    env: Mapping[str, str] | None = None,
    platform_name: str | None = None,
    require_executable: bool = True,
) -> tuple[Path | None, list[Path]]:
    """Locate a prebuilt `governance-check` binary across Windows, Linux, and macOS."""
    active_env = os.environ if env is None else env
    plat = (platform_name if platform_name is not None else sys.platform).lower()
    is_win = plat.startswith("win")
    bin_name = "governance-check.exe" if is_win else "governance-check"

    raw_candidates: list[Path] = []
    explicit = active_env.get("GOVERNANCE_CHECK_BIN", "").strip()
    if explicit:
        raw_candidates.append(Path(explicit))

    target_dirs: list[Path] = []
    cargo_target = active_env.get("CARGO_TARGET_DIR", "").strip()
    if cargo_target:
        target_dirs.append(Path(cargo_target))
    target_dirs.append(repo_root / "code/rust/target")
    temp_root = (
        active_env.get("TMPDIR")
        or active_env.get("TEMP")
        or active_env.get("TMP")
        or (tempfile.gettempdir() if env is None else "")
    ).strip()
    if temp_root:
        target_dirs.append(Path(temp_root) / "target_gov_inv")

    for tdir in target_dirs:
        raw_candidates.append(tdir / "debug" / bin_name)
        raw_candidates.append(tdir / "release" / bin_name)

    candidates: list[Path] = []
    seen: set[str] = set()
    for cand in raw_candidates:
        key = str(cand)
        if key not in seen:
            seen.add(key)
            candidates.append(cand)

    for cand in candidates:
        if cand.is_file() and (is_win or not require_executable or os.access(cand, os.X_OK)):
            return cand.resolve(), candidates
    return None, candidates


def check_exact_profile_float_usage(
    source_text: str,
    score_obj: dict[str, Any],
    source_rel: str,
) -> list[str]:
    """Verify Exact-profile Rust production code with `f32`/`f64` does not receive `G2 >= C`."""
    errors: list[str] = []
    if score_obj.get("schema_version") != "2.0.0":
        return errors
    profile = score_obj.get("profile")
    g2 = (score_obj.get("gates") or {}).get("G2")
    prod_text = mask_rust_cfg_test_blocks(strip_rust_comments_and_strings(source_text))
    if (
        profile == "Exact"
        and g2 in ("C", "B", "A", "A+")
        and _RUST_FLOAT_TYPE_RE.search(prod_text)
    ):
        errors.append(
            f"{source_rel}: Exact profile with f32/f64 in non-test code cannot receive G2={g2!r}"
        )
    return errors


def check_lean_sorry_and_incomplete_g4(
    lean_text: str,
    score_obj: dict[str, Any],
    source_rel: str,
) -> list[str]:
    """Verify Lean 4 active `sorry` caps G3/G4 at E (never >= D) and incomplete Lean has G4=None."""
    errors: list[str] = []
    if score_obj.get("schema_version") != "2.0.0":
        return errors
    gates = score_obj.get("gates") or {}
    if has_lean_sorry(lean_text):
        if gates.get("G3") != "E" and gates.get("G4") != "E":
            errors.append(
                f"{source_rel}: active Lean sorry requires G3='E' or G4='E', got G3={gates.get('G3')!r}, G4={gates.get('G4')!r}"
            )
        comp_grade = score_obj.get("composite_grade")
        if comp_grade in ("D", "C", "B", "A", "A+"):
            errors.append(
                f"{source_rel}: active Lean sorry cannot achieve composite_grade={comp_grade!r}"
            )
    if score_obj.get("is_complete") is False and gates.get("G4") is not None:
        errors.append(
            f"{source_rel}: incomplete Lean assessment must keep G4=None, got {gates.get('G4')!r}"
        )
    return errors


def find_residual_cache_dirs(repo_root: Path, subpaths: Sequence[str]) -> list[str]:
    """Return any residual `scratch` or `.pytest_cache` directories inside `subpaths`."""
    found: list[str] = []
    for sub in subpaths:
        base = repo_root if sub == "." else repo_root / sub
        if not base.is_dir():
            continue
        if sub in (".", "governance/e2e_yaml_audit"):
            for target_name in ("scratch", ".pytest_cache"):
                candidate = base / target_name
                if candidate.exists():
                    found.append(candidate.relative_to(repo_root).as_posix())
        else:
            for dirpath, dirnames, _ in os.walk(base):
                cur = Path(dirpath)
                for dn in sorted(dirnames):
                    if dn in ("scratch", ".pytest_cache"):
                        found.append((cur / dn).relative_to(repo_root).as_posix())
                dirnames[:] = [d for d in dirnames if d not in (".git", "target", ".lake")]
    return sorted(set(found))
