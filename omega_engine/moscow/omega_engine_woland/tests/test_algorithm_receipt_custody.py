"""Real-writer falsifiers for algorithm evidence retained in Woland bundles.

AuthorityEffect: None. These tests run no seats, providers, or autonomous bouts.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import pytest

from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.persistence import (
    content_addressed_receipt_id,
    ddc_trace_digest,
    persist_bout_run_folder,
    recompute_receipt_id,
)


def _bundle() -> tuple[dict[str, Any], dict[str, Any], list[dict[str, Any]]]:
    steps = [
        {
            "letter": "R",
            "before_class": "CandidateProposed",
            "after_class": "Checker_ACCEPTED",
            "carrier_hash": "sha256:" + "a" * 64,
            "witness_hash": "sha256:" + "b" * 64,
            "receipt_sha256": "sha256:" + "c" * 64,
            "authority_effect": "None",
            "phi_1": "1/2",
            "gamma_2": "0",
        }
    ]
    metadata = {
        "ddc_trace_hash": ddc_trace_digest(steps, native_support=DefaultNativeOperationPort()),
        "carrier_degree": 1,
        "lggr_joint_kernel_status": "OPEN_RESIDUAL",
        "measurement_status": "MEASURED",
        "phi1": "1/2",
        "gamma2": "0",
        "defect_count": 1,
    }
    summary = {
        **metadata,
        "task_key": "custody",
        "selected_candidate_id": "candidate",
        "status": "BOUNDED_RESIDUAL",
        "authority_effect": "None",
        "carrier_measurement": {
            "status": "MEASURED",
            "phi1": "1/2",
            "gamma2": "0",
            "defect_count": 1,
            "certificate_verified": True,
        },
    }
    receipt_id = content_addressed_receipt_id("Custody example", steps, summary, native_support=DefaultNativeOperationPort())
    summary["receipt_id"] = receipt_id
    receipt = {key: value for key, value in summary.items() if key != "carrier_measurement"}
    return receipt, summary, steps


def _persist(root: Path, receipt: dict[str, Any], summary: dict[str, Any], steps: list[Any]):
    return persist_bout_run_folder(root, "custody", receipt, "Custody example", steps, summary, native_support=DefaultNativeOperationPort())


def _assert_refused_without_partial_bundle(root: Path, result, reason: str) -> None:
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "RUN_FOLDER_PERSIST_FAILED"
    assert reason in refusal.message
    assert list((root / "runs").iterdir()) == []


def test_real_writer_binds_trace_bytes_and_keeps_content_addressed_identity(tmp_path: Path) -> None:
    receipt, summary, steps = _bundle()
    directory = _persist(tmp_path, receipt, summary, steps).unwrap()
    saved = json.loads((directory / "receipt.json").read_text(encoding="utf-8"))
    tape = (directory / "dda_actions.jsonl").read_bytes()
    assert saved["ddc_trace_hash"] == "sha256:" + hashlib.sha256(tape).hexdigest()
    assert saved["ddc_trace_hash"] == summary["ddc_trace_hash"]
    assert saved["receipt_id"] == recompute_receipt_id(directory, native_support=DefaultNativeOperationPort())
    assert saved["carrier_degree"] == summary["carrier_degree"] == 1


@pytest.mark.parametrize("source", ["receipt", "summary"])
def test_forged_trace_digest_is_refused(tmp_path: Path, source: str) -> None:
    receipt, summary, steps = _bundle()
    payload = receipt if source == "receipt" else summary
    payload["ddc_trace_hash"] = "sha256:" + "0" * 64
    _assert_refused_without_partial_bundle(
        tmp_path, _persist(tmp_path, receipt, summary, steps), "DDC_TRACE_DIGEST_MISMATCH"
    )


@pytest.mark.parametrize(
    "key,value",
    [
        ("carrier_degree", 2),
        ("lggr_joint_kernel_status", "ZERO_ON_DECLARED_CARRIER"),
        ("phi1", "0"),
        ("gamma2", "1"),
        ("measurement_status", "NOT_MEASURED"),
        ("defect_count", 0),
    ],
)
def test_conflicting_receipt_and_summary_metadata_is_refused(
    tmp_path: Path, key: str, value: Any
) -> None:
    receipt, summary, steps = _bundle()
    summary[key] = value
    _assert_refused_without_partial_bundle(
        tmp_path, _persist(tmp_path, receipt, summary, steps), "ALGORITHM_METADATA_MISMATCH"
    )


@pytest.mark.parametrize("key,value", [("phi1", "0"), ("certificate_verified", False)])
def test_nested_carrier_evidence_cannot_disagree_with_declared_measurement(
    tmp_path: Path, key: str, value: Any
) -> None:
    receipt, summary, steps = _bundle()
    summary["carrier_measurement"][key] = value
    _assert_refused_without_partial_bundle(
        tmp_path, _persist(tmp_path, receipt, summary, steps), "ALGORITHM_METADATA_MISMATCH"
    )


def test_checker_trace_metrics_must_describe_the_retained_measurement(tmp_path: Path) -> None:
    receipt, summary, steps = _bundle()
    steps[0]["phi_1"] = "0"
    receipt["ddc_trace_hash"] = summary["ddc_trace_hash"] = ddc_trace_digest(steps, native_support=DefaultNativeOperationPort())
    _assert_refused_without_partial_bundle(
        tmp_path, _persist(tmp_path, receipt, summary, steps), "checker trace disagrees on phi1"
    )


def test_empty_tape_remains_unmeasured(tmp_path: Path) -> None:
    summary = {"task_key": "custody", "receipt_id": "legacy", "status": "REFUSED"}
    directory = _persist(tmp_path, dict(summary), summary, []).unwrap()
    saved = json.loads((directory / "receipt.json").read_text(encoding="utf-8"))
    assert saved["ddc_trace_hash"] is None
    assert (directory / "dda_actions.jsonl").read_bytes() == b""


def test_writer_derives_digest_from_the_single_serialization_it_writes(tmp_path: Path) -> None:
    class StatefulStep:
        def __init__(self) -> None:
            self.calls = 0

        def to_dict(self) -> dict[str, Any]:
            self.calls += 1
            return {"letter": "I", "call": self.calls}

    step = StatefulStep()
    summary = {"task_key": "custody", "receipt_id": "legacy", "status": "REFUSED"}
    directory = _persist(tmp_path, dict(summary), summary, [step]).unwrap()
    saved = json.loads((directory / "receipt.json").read_text(encoding="utf-8"))
    assert step.calls == 1
    assert saved["ddc_trace_hash"] == (
        "sha256:" + hashlib.sha256((directory / "dda_actions.jsonl").read_bytes()).hexdigest()
    )
