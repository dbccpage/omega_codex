"""Retained replay evidence checked against actual diff-oracle executions.

These tests run the Python diff oracle and its isolated pytest subprocesses.
They do not substitute for the native producer/seal replay tests.
AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.evidence import CheckerVerdict, sha256_ref
from omega_engine_woland.domain.genealogy import CemeteryHeadstoneV1
from omega_engine_woland.infrastructure.diff_oracle import DiffOracleCandidateChecker
from omega_engine_woland.replay_evidence import (
    verify_headstone,
    verify_oracle_binding,
    verify_retained_oracle_receipt,
)

BASE = "def add(a, b):\n    return a + b\n"
RIGHT = BASE + "\ndef sub(a, b):\n    return a - b\n"
WRONG = BASE + "\ndef sub(a, b):\n    return b - a\n"
RUN_KEY = "evidence_contracts"


@pytest.fixture(scope="module")
def oracle_samples(tmp_path_factory: pytest.TempPathFactory) -> dict:
    workspace = tmp_path_factory.mktemp("oracle_contracts")
    (workspace / "domain").mkdir()
    (workspace / "tests").mkdir()
    base = workspace / "domain" / "calc.py"
    test = workspace / "tests" / "test_calc.py"
    base.write_text(BASE, encoding="utf-8")
    test.write_text(
        "from domain.calc import add, sub\n"
        "def test_result():\n    assert add(2, 3) == 5\n    assert sub(7, 4) == 3\n",
        encoding="utf-8",
    )
    oracle = DiffOracleCandidateChecker()
    samples = {}
    for name, source, verdict in (
        ("accepted", RIGHT, CheckerVerdict.ACCEPTED),
        ("rejected", WRONG, CheckerVerdict.REJECTED),
        ("invalid_ast", "def broken(:\n", CheckerVerdict.REJECTED),
    ):
        check = oracle.check_candidate(
            run_key=RUN_KEY,
            objective="Add subtraction",
            candidate_id=f"cand_{name}",
            candidate_bytes=source.encode(),
            carrier_context={
                "base_file_path": str(base),
                "test_file_path": str(test),
                "workspace_dir": str(workspace),
            },
        ).unwrap()
        assert check.verdict is verdict
        samples[name] = json.loads(check.checker_receipt_bytes)
    return samples


def _bound(receipt: dict, original: dict):
    return verify_oracle_binding(
        receipt,
        r_idx=1,
        r_meta={
            "oracle_verdict": original["verdict"],
            "killed": original["verdict"] == "REJECTED",
            "headstone_file": None,
        },
        run_key=RUN_KEY,
        cand_id=original["candidate_id"],
        cand_digest=original["candidate_content_sha256"],
        base_digest=original["base_file_sha256"],
        diff_digest=original["diff_sha256"],
        checker_id="external_diff_oracle",
    )


@pytest.mark.parametrize("kind", ["accepted", "rejected", "invalid_ast"])
def test_actual_oracle_receipt_survives_retention(oracle_samples: dict, tmp_path: Path, kind: str):
    receipt = oracle_samples[kind]
    raw = json.dumps(receipt).encode()
    (tmp_path / "oracle_receipt.json").write_bytes(raw)
    parsed, digest = verify_retained_oracle_receipt(
        tmp_path, 1, {"oracle_receipt_sha256": sha256_ref(raw)}
    ).unwrap()
    assert digest == sha256_ref(raw)
    assert _bound(parsed, receipt).unwrap() is CheckerVerdict(receipt["verdict"])


@pytest.mark.parametrize(
    ("field", "value", "code"),
    [
        (
            "schema_version",
            "omega.woland.diff-oracle-check.v999",
            "ORACLE_RECEIPT_BINDING_MISMATCH",
        ),
        ("authority_effect", "Execute", "ORACLE_RECEIPT_BINDING_MISMATCH"),
        ("diff_sha256", sha256_ref(b"another patch"), "ORACLE_RECEIPT_BINDING_MISMATCH"),
        ("candidate_id", "cand_other", "ORACLE_RECEIPT_BINDING_MISMATCH"),
        ("checker_id", "other_checker", "ORACLE_RECEIPT_BINDING_MISMATCH"),
        ("test_exit_code", 1, "ORACLE_OUTCOME_CONTRADICTS_VERDICT"),
        ("test_exit_code", False, "ORACLE_RECEIPT_CORRUPT"),
        ("ast_valid", 1, "ORACLE_RECEIPT_CORRUPT"),
        ("reason", None, "ORACLE_RECEIPT_CORRUPT"),
        ("test_stdout_excerpt", [], "ORACLE_RECEIPT_CORRUPT"),
    ],
)
def test_rehashed_receipt_still_needs_semantic_binding(
    oracle_samples: dict, tmp_path: Path, field: str, value: object, code: str
):
    original = oracle_samples["accepted"]
    changed = copy.deepcopy(original)
    changed[field] = value
    raw = json.dumps(changed).encode()
    (tmp_path / "oracle_receipt.json").write_bytes(raw)
    parsed, _ = verify_retained_oracle_receipt(
        tmp_path, 1, {"oracle_receipt_sha256": sha256_ref(raw)}
    ).unwrap()
    assert _bound(parsed, original).unwrap_err().code == code


def test_invalid_ast_cannot_claim_a_test_run(oracle_samples: dict):
    original = oracle_samples["invalid_ast"]
    changed = dict(original, test_exit_code=1)
    assert _bound(changed, original).unwrap_err().code == "ORACLE_OUTCOME_CONTRADICTS_VERDICT"


@pytest.mark.parametrize(
    "raw",
    [
        b"null",
        b"[]",
        b'{"verdict":"REJECTED","verdict":"ACCEPTED"}',
        b'{"x":NaN}',
        b"\xff",
        b"[" * 1100 + b"]" * 1100,
    ],
)
def test_rehashed_ambiguous_or_nonobject_receipt_refuses(tmp_path: Path, raw: bytes):
    (tmp_path / "oracle_receipt.json").write_bytes(raw)
    result = verify_retained_oracle_receipt(tmp_path, 1, {"oracle_receipt_sha256": sha256_ref(raw)})
    assert result.unwrap_err().code == "ORACLE_RECEIPT_CORRUPT"


def test_unreadable_receipt_is_a_typed_refusal(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    path = tmp_path / "oracle_receipt.json"
    path.write_bytes(b"{}")
    original = Path.read_bytes

    def unreadable(self, *args, **kwargs):
        if self == path:
            raise PermissionError("receipt read denied")
        return original(self, *args, **kwargs)

    monkeypatch.setattr(Path, "read_bytes", unreadable)
    result = verify_retained_oracle_receipt(
        tmp_path, 1, {"oracle_receipt_sha256": sha256_ref(b"{}")}
    )
    assert result.unwrap_err().code == "ORACLE_RECEIPT_READ_FAILED"


def _cemetery(tmp_path: Path, receipt: dict) -> tuple[Path, Path, dict, dict]:
    run_dir = tmp_path / "runs" / RUN_KEY
    round_dir = run_dir / "round_1"
    round_dir.mkdir(parents=True)
    raw_receipt = json.dumps(receipt).encode()
    headstone = CemeteryHeadstoneV1(
        candidate_id=receipt["candidate_id"],
        run_key=RUN_KEY,
        scene_id="act5_independent_witness",
        cause_of_death=f"ORACLE_REJECTED: {receipt['reason']}",
        killing_seat_id="seat_koroviev",
        evidence_refs=(sha256_ref(raw_receipt),),
        candidate_payload_sha256=receipt["candidate_content_sha256"],
        round_index=1,
    ).to_dict()
    relative = f"cemetery/{receipt['candidate_id']}_{RUN_KEY}.headstone.json"
    (tmp_path / "cemetery").mkdir()
    raw = json.dumps(headstone).encode()
    (tmp_path / relative).write_bytes(raw)
    (round_dir / "headstone.json").write_bytes(raw)
    terms = dict(
        r_idx=1,
        r_meta={"headstone_file": relative},
        run_key=RUN_KEY,
        cand_id=receipt["candidate_id"],
        cand_digest=receipt["candidate_content_sha256"],
        receipt=receipt,
        receipt_sha256=sha256_ref(raw_receipt),
    )
    return run_dir, round_dir, headstone, terms


def test_real_headstone_and_portable_round_copy(oracle_samples: dict, tmp_path: Path):
    run_dir, round_dir, _, terms = _cemetery(tmp_path, oracle_samples["rejected"])
    assert verify_headstone(run_dir, round_dir, **terms).is_ok
    (tmp_path / terms["r_meta"]["headstone_file"]).unlink()
    assert verify_headstone(run_dir, round_dir, **terms).unwrap() == "headstone.json"


@pytest.mark.parametrize(
    ("field", "value", "code"),
    [
        ("round_index", True, "HEADSTONE_BINDING_MISMATCH"),
        ("scene_id", "another_scene", "HEADSTONE_BINDING_MISMATCH"),
        ("killing_seat_id", "another_seat", "HEADSTONE_BINDING_MISMATCH"),
        ("headstone_id", sha256_ref(b"another identity"), "HEADSTONE_CORRUPT"),
    ],
)
def test_rewritten_cemetery_identity_refuses(
    oracle_samples: dict, tmp_path: Path, field: str, value: object, code: str
):
    run_dir, round_dir, headstone, terms = _cemetery(tmp_path, oracle_samples["rejected"])
    headstone[field] = value
    raw = json.dumps(headstone).encode()
    (tmp_path / terms["r_meta"]["headstone_file"]).write_bytes(raw)
    (round_dir / "headstone.json").write_bytes(raw)
    assert verify_headstone(run_dir, round_dir, **terms).unwrap_err().code == code


def test_wrong_headstone_reference_cannot_fall_back_to_round_copy(
    oracle_samples: dict, tmp_path: Path
):
    run_dir, round_dir, _, terms = _cemetery(tmp_path, oracle_samples["rejected"])
    terms["r_meta"]["headstone_file"] = "../unrelated.headstone.json"
    assert (
        verify_headstone(run_dir, round_dir, **terms).unwrap_err().code
        == "HEADSTONE_BINDING_MISMATCH"
    )


def test_unreadable_headstone_is_a_typed_refusal(
    oracle_samples: dict, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
):
    run_dir, round_dir, _, terms = _cemetery(tmp_path, oracle_samples["rejected"])
    path = tmp_path / terms["r_meta"]["headstone_file"]
    original = Path.read_bytes

    def unreadable(self, *args, **kwargs):
        if self == path:
            raise PermissionError("headstone read denied")
        return original(self, *args, **kwargs)

    monkeypatch.setattr(Path, "read_bytes", unreadable)
    assert (
        verify_headstone(run_dir, round_dir, **terms).unwrap_err().code == "HEADSTONE_READ_FAILED"
    )


def test_headstone_symlink_loop_is_a_typed_refusal(oracle_samples: dict, tmp_path: Path):
    run_dir, round_dir, _, terms = _cemetery(tmp_path, oracle_samples["rejected"])
    path = tmp_path / terms["r_meta"]["headstone_file"]
    path.unlink()
    path.symlink_to(path.name)
    assert (
        verify_headstone(run_dir, round_dir, **terms).unwrap_err().code == "HEADSTONE_READ_FAILED"
    )
