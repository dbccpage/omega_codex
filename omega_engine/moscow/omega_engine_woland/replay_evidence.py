"""Retained diff-oracle and cemetery evidence checks for bout replay.

These checks inspect recorded bytes and their declared task bindings. They do not
replace a fresh oracle execution or the native Woland seal check.
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.canonical import strict_json_loads
from omega_engine_woland.domain.evidence import CheckerVerdict, sha256_ref
from omega_engine_woland.domain.genealogy import CemeteryHeadstoneV1

_LOCUS = "omega_engine_woland.replay"


def _refuse(code: str, message: str) -> Err[Refusal]:
    return Err(Refusal(code=code, message=message, locus=_LOCUS))


def _json_object(data: bytes) -> dict[str, Any]:
    value = strict_json_loads(data)
    if not isinstance(value, dict):
        raise ValueError("expected a JSON object")
    return value


def verify_retained_oracle_receipt(
    round_dir: Path, r_idx: Any, r_meta: dict[str, Any]
) -> Result[tuple[dict[str, Any], str], Refusal]:
    """The retained checker receipt exists, matches the manifest digest and parses."""
    expected = r_meta.get("oracle_receipt_sha256")
    if not isinstance(expected, str) or not expected:
        return _refuse(
            "ORACLE_RECEIPT_REF_MISSING", f"Round {r_idx} names no oracle_receipt_sha256"
        )
    path = round_dir / "oracle_receipt.json"
    if not path.is_file():
        return _refuse("ORACLE_RECEIPT_MISSING", f"Missing oracle_receipt.json in round {r_idx}")
    try:
        data = path.read_bytes()
    except OSError as exc:
        return _refuse(
            "ORACLE_RECEIPT_READ_FAILED", f"Round {r_idx} oracle receipt cannot be read: {exc}"
        )
    if sha256_ref(data) != expected:
        return _refuse(
            "ORACLE_RECEIPT_DIGEST_MISMATCH", f"Oracle receipt digest mismatch in round {r_idx}"
        )
    try:
        receipt = _json_object(data)
    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
        return _refuse("ORACLE_RECEIPT_CORRUPT", f"Round {r_idx} oracle receipt is not JSON: {exc}")
    return Ok((receipt, expected))


def _verify_oracle_outcome(
    receipt: dict[str, Any], r_idx: Any, verdict: CheckerVerdict
) -> Result[None, Refusal]:
    """The recorded outcome has the types and consistency emitted by the diff oracle."""
    ast_valid = receipt.get("ast_valid")
    exit_code = receipt.get("test_exit_code")
    reason = receipt.get("reason")
    if (
        not isinstance(ast_valid, bool)
        or not isinstance(exit_code, int)
        or isinstance(exit_code, bool)
        or not isinstance(reason, str)
        or not reason.strip()
    ):
        return _refuse(
            "ORACLE_RECEIPT_CORRUPT", f"Round {r_idx} oracle outcome has invalid field types"
        )
    streams = (
        ("test_stdout_excerpt", "test_stderr_excerpt")
        if ast_valid
        else ("test_stdout", "test_stderr")
    )
    if any(not isinstance(receipt.get(field), str) for field in streams):
        return _refuse(
            "ORACLE_RECEIPT_CORRUPT", f"Round {r_idx} oracle output fields are missing or invalid"
        )
    if not ast_valid and exit_code != -1:
        return _refuse(
            "ORACLE_OUTCOME_CONTRADICTS_VERDICT",
            f"Round {r_idx} invalid AST claims a test execution",
        )
    accepted = ast_valid and exit_code == 0
    if (verdict is CheckerVerdict.ACCEPTED) != accepted:
        return _refuse(
            "ORACLE_OUTCOME_CONTRADICTS_VERDICT",
            f"Round {r_idx} AST/test outcome contradicts {verdict.value}",
        )
    return Ok(None)


def verify_oracle_binding(
    receipt: dict[str, Any],
    *,
    r_idx: Any,
    r_meta: dict[str, Any],
    run_key: str,
    cand_id: Any,
    cand_digest: str,
    base_digest: str,
    diff_digest: str,
    checker_id: str,
) -> Result[CheckerVerdict, Refusal]:
    """The retained receipt names this candidate, checker, task and the manifest verdict."""
    expected_fields = {
        "schema_version": "omega.woland.diff-oracle-check.v1",
        "authority_effect": "None",
        "candidate_id": cand_id,
        "candidate_content_sha256": cand_digest,
        "checker_id": checker_id,
        "run_key": run_key,
        "base_file_sha256": base_digest,
        "diff_sha256": diff_digest,
        "verdict": r_meta.get("oracle_verdict"),
    }
    for field, expected in expected_fields.items():
        if receipt.get(field) != expected:
            return _refuse(
                "ORACLE_RECEIPT_BINDING_MISMATCH",
                f"Round {r_idx} oracle receipt {field} is {receipt.get(field)!r}, expected {expected!r}",
            )
    try:
        verdict = CheckerVerdict(r_meta.get("oracle_verdict"))
    except ValueError:
        return _refuse("ORACLE_VERDICT_UNKNOWN", f"Round {r_idx} records an unknown verdict")
    if verdict is CheckerVerdict.NOT_MEASURED:
        return _refuse(
            "ORACLE_VERDICT_UNKNOWN", f"Round {r_idx} retains no measured oracle verdict"
        )
    outcome = _verify_oracle_outcome(receipt, r_idx, verdict)
    if isinstance(outcome, Err):
        return outcome
    killed = r_meta.get("killed")
    if type(killed) is not bool or killed != (verdict is CheckerVerdict.REJECTED):
        return _refuse(
            "KILLED_STATUS_CONTRADICTS_VERDICT",
            f"Round {r_idx} killed={killed!r} contradicts verdict {verdict.value}",
        )
    if not killed and r_meta.get("headstone_file"):
        return _refuse(
            "HEADSTONE_FOR_SURVIVOR", f"Round {r_idx} names a headstone for an unkilled candidate"
        )
    return Ok(verdict)


def verify_headstone(
    run_folder: Path,
    round_dir: Path,
    *,
    r_idx: Any,
    r_meta: dict[str, Any],
    run_key: str,
    cand_id: Any,
    cand_digest: str,
    receipt: dict[str, Any],
    receipt_sha256: str,
) -> Result[str, Refusal]:
    """The cemetery record binds this candidate, its cause and the retained receipt."""
    headstone_rel = r_meta.get("headstone_file")
    if not isinstance(headstone_rel, str) or not headstone_rel:
        return _refuse(
            "HEADSTONE_REF_MISSING", f"Killed candidate has no headstone reference in round {r_idx}"
        )
    expected_ref = f"cemetery/{cand_id}_{run_key}.headstone.json"
    if headstone_rel != expected_ref:
        return _refuse(
            "HEADSTONE_BINDING_MISMATCH",
            f"Round {r_idx} names a headstone outside its candidate/run binding",
        )
    try:
        cemetery = (run_folder.parent.parent / "cemetery").resolve()
        headstone_path = (run_folder.parent.parent / headstone_rel).resolve()
    except (OSError, RuntimeError, ValueError) as exc:
        return _refuse(
            "HEADSTONE_READ_FAILED", f"Round {r_idx} headstone path cannot be resolved: {exc}"
        )
    if not headstone_path.is_relative_to(cemetery):
        return _refuse(
            "HEADSTONE_BINDING_MISMATCH", f"Round {r_idx} headstone escapes the cemetery"
        )
    # A non-strict resolve() ignores symlink loops on Python 3.13, and is_file() then
    # reports False, which would let the round copy stand in for an unreadable cemetery
    # record. Only a missing record may fall back to the round copy.
    try:
        (run_folder.parent.parent / headstone_rel).stat()
    except FileNotFoundError:
        pass
    except OSError as exc:
        return _refuse(
            "HEADSTONE_READ_FAILED", f"Round {r_idx} headstone cannot be read: {exc}"
        )
    copies = [p for p in (headstone_path, round_dir / "headstone.json") if p.is_file()]
    if not copies:
        return _refuse(
            "HEADSTONE_FILE_MISSING", f"Cemetery headstone file missing: {headstone_rel}"
        )
    try:
        data = copies[0].read_bytes()
        if any(copy.read_bytes() != data for copy in copies[1:]):
            return _refuse(
                "HEADSTONE_COPIES_DIFFER", f"Round {r_idx} cemetery and round headstones differ"
            )
    except OSError as exc:
        return _refuse("HEADSTONE_READ_FAILED", f"Round {r_idx} headstone cannot be read: {exc}")
    try:
        headstone = _json_object(data)
    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
        return _refuse("HEADSTONE_CORRUPT", f"Round {r_idx} headstone is not JSON: {exc}")
    expected_fields = {
        "candidate_id": cand_id,
        "run_key": run_key,
        "round_index": r_idx,
        "scene_id": "act5_independent_witness",
        "killing_seat_id": "seat_koroviev",
        "candidate_payload_sha256": cand_digest,
        "cause_of_death": f"ORACLE_REJECTED: {receipt.get('reason')}",
        "evidence_refs": [receipt_sha256],
    }
    for field, expected in expected_fields.items():
        if type(headstone.get(field)) is not type(expected) or headstone.get(field) != expected:
            code = (
                "HEADSTONE_PAYLOAD_MISMATCH"
                if field == "candidate_payload_sha256"
                else "HEADSTONE_BINDING_MISMATCH"
            )
            return _refuse(
                code,
                f"Round {r_idx} headstone {field} is {headstone.get(field)!r}, expected {expected!r}",
            )
    try:
        CemeteryHeadstoneV1.from_dict(headstone)
    except (ValueError, TypeError) as exc:
        return _refuse(
            "HEADSTONE_CORRUPT", f"Round {r_idx} headstone identity/shape is invalid: {exc}"
        )
    return Ok(copies[0].name)
