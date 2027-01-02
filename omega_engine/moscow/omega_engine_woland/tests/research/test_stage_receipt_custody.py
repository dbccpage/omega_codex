"""Receipt tape preservation and the explicit no-DDA-trace boundary.

These finite checks do not establish authenticated or tamper-evident stage
history, independently verified execution, or residual measurements.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

from omega_engine_woland.use_cases.research.stage_driver import (
    StageDriver,
    StageDriverError,
    StageReceipt,
)


def _receipt(status: str = "COMPLETED", **overrides: object) -> StageReceipt:
    fields = {
        "receipt_id": f"receipt-{status}",
        "job_id": "job-receipt-only",
        "stage_id": "stage_0_redteam",
        "skill_id": "paper-redteam-dialogue",
        "result_token": "caller-supplied-status",
        "status": status,
        "residual_open_ids": ["R-STILL-OPEN"],
        "note": "submitted metadata, not execution evidence",
        "tree_sha256": "caller-supplied-tree",
        "created_at_utc": "2026-09-06T00:00:00+00:00",
    }
    fields.update(overrides)
    return StageReceipt(**fields)


@pytest.mark.parametrize("status", ["STARTED", "COMPLETED", "SKIPPED", "FAILED"])
def test_append_retains_receipt_identity_and_exact_v1_contents(tmp_path, status):
    driver = StageDriver(tmp_path / "job")
    receipt = _receipt(status)
    expected = {
        "schema_version": "omega.oears.stage_receipt.v1",
        "receipt_id": f"receipt-{status}",
        "job_id": "job-receipt-only",
        "stage_id": "stage_0_redteam",
        "skill_id": "paper-redteam-dialogue",
        "result_token": "caller-supplied-status",
        "status": status,
        "residual_open_ids": ["R-STILL-OPEN"],
        "note": "submitted metadata, not execution evidence",
        "tree_sha256": "caller-supplied-tree",
        "created_at_utc": "2026-09-06T00:00:00+00:00",
        "authority_effect": "None",
        "claims_global_green": False,
        "sprint": "sprint-oe-paper-007-0",
        "actor_role": "evaluator",
        "event_type": {
            "STARTED": "measurement",
            "COMPLETED": "evaluation_receipt",
            "SKIPPED": "evaluation_receipt",
            "FAILED": "finding",
        }[status],
        "claims_pass": False,
        "source_mutated_after_build": False,
        "post_build": False,
    }

    assert driver.append_receipt(receipt) is receipt

    assert receipt.to_dict() == expected
    assert driver.list_receipts() == [expected]
    assert driver.tape_path.read_bytes() == (
        json.dumps(expected, sort_keys=True) + os.linesep
    ).encode("utf-8")
    assert list(driver.job_dir.iterdir()) == [driver.tape_path]


def test_append_preserves_ordered_history_bytes_without_rewriting(tmp_path):
    driver = StageDriver(tmp_path / "job")
    historical = [_receipt("STARTED").to_dict(), _receipt("FAILED").to_dict()]
    historical[0]["historical_extra_field"] = "preserve, not endorse"
    prefix = (
        json.dumps(historical[0], separators=(",", ":"))
        + "\r\n\n"
        + json.dumps(historical[1], indent=None)
        + "\n"
    ).encode("utf-8")
    driver.tape_path.write_bytes(prefix)
    receipt = _receipt("COMPLETED")

    assert driver.append_receipt(receipt) is receipt

    assert driver.tape_path.read_bytes() == prefix + (
        json.dumps(receipt.to_dict(), sort_keys=True) + os.linesep
    ).encode("utf-8")
    assert driver.list_receipts() == [*historical, receipt.to_dict()]
    assert driver.pipeline_status()["receipt_count"] == 3


def test_real_tape_open_failure_is_not_reported_as_success(tmp_path):
    driver = StageDriver(tmp_path / "job")
    # A real directory/file collision fails on Windows and POSIX, without mocks.
    driver.tape_path.mkdir()

    with pytest.raises(OSError):
        driver.append_receipt(_receipt())

    assert driver.tape_path.is_dir()
    assert list(driver.tape_path.iterdir()) == []
    assert driver.list_receipts() == []


@pytest.mark.parametrize("existing_history", [False, True])
def test_role_refusal_does_not_create_or_extend_tape(tmp_path, existing_history):
    driver = StageDriver(tmp_path / "job")
    if existing_history:
        driver.append_receipt(_receipt("STARTED"))
    before = driver.tape_path.read_bytes() if existing_history else None
    rejected = _receipt(
        actor_role="proposer",
        event_type="candidate_patch",
        claims_pass=True,
    )

    with pytest.raises(StageDriverError, match="transition refused"):
        driver.append_receipt(rejected)

    if before is None:
        assert not driver.tape_path.exists()
        assert driver.list_receipts() == []
    else:
        assert driver.tape_path.read_bytes() == before
        assert driver.list_receipts() == [_receipt("STARTED").to_dict()]


def test_rebuild_refusal_preserves_prior_receipt_and_bytes(tmp_path):
    driver = StageDriver(tmp_path / "job")
    built = _receipt(
        receipt_id="build-receipt",
        stage_id=driver.BUILD_STAGE_ID,
        skill_id="paper-build",
    )
    driver.append_receipt(built)
    before = driver.tape_path.read_bytes()

    with pytest.raises(StageDriverError, match="rebuild required"):
        driver.append_receipt(_receipt(source_mutated_after_build=True))

    assert driver.tape_path.read_bytes() == before
    assert driver.list_receipts() == [built.to_dict()]


def test_stage_driver_does_not_request_dda_tracing(tmp_path):
    """Deny StageDriver's DDA imports and trace writes, not parent imports.

    Inherited Woland, stage, and engine imports are outside this finite boundary;
    this test does not establish whole-package import purity.
    """
    repository = Path(__file__).resolve().parents[3]
    script = textwrap.dedent(
        """
        import builtins
        import json
        import sys
        from pathlib import Path

        sys.path.insert(0, sys.argv[1])
        root = Path(sys.argv[2])
        stage_module = "omega_engine_woland.use_cases.research.stage_driver"
        blocked = (
            "omega_discrete_deformation_algebra",
            "omega_engine.crates.discrete_deformation_algebra",
        )
        attempted_imports = []
        attempted_traces = []
        original_import = builtins.__import__

        def deny_dda_import(name, globals=None, locals=None, fromlist=(), level=0):
            origin = (globals or {}).get("__name__")
            if origin == stage_module and any(name == prefix or name.startswith(prefix + ".") for prefix in blocked):
                attempted_imports.append(name)
                raise RuntimeError("DDA_IMPORT_FORBIDDEN")
            return original_import(name, globals, locals, fromlist, level)

        def deny_trace_write(event, args):
            if event not in ("open", "os.mkdir") or not isinstance(args[0], (str, bytes)):
                return
            path = Path(args[0].decode() if isinstance(args[0], bytes) else args[0])
            if {"dda_traces", "traces_dda"}.intersection(path.parts) or path.name.endswith("_dda_trace.jsonl"):
                attempted_traces.append(str(path))
                raise RuntimeError("DDA_TRACE_IO_FORBIDDEN")

        builtins.__import__ = deny_dda_import
        sys.addaudithook(deny_trace_write)
        from omega_engine_woland.use_cases.research.stage_driver import StageDriver, StageReceipt

        driver = StageDriver(root / "job")
        for status in ("STARTED", "COMPLETED", "SKIPPED", "FAILED"):
            receipt = StageReceipt.issue(
                job_id="receipt-only", stage_id="stage_0_redteam",
                status=status, result_token="submitted", residual_open_ids=["R-OPEN"],
            )
            assert driver.append_receipt(receipt) is receipt
        records = driver.list_receipts()
        assert [row["status"] for row in records] == ["STARTED", "COMPLETED", "SKIPPED", "FAILED"]
        assert all(row["residual_open_ids"] == ["R-OPEN"] for row in records)
        assert attempted_imports == [], attempted_imports
        assert attempted_traces == [], attempted_traces
        assert sorted(str(path.relative_to(root)) for path in root.rglob("*")) == ["job", str(Path("job") / "stages.ndjson")]

        # Negative witnesses: StageDriver-origin imports and all trace I/O refuse.
        for prefix in blocked:
            try:
                __import__(prefix + ".dda_trace_logger", {"__name__": stage_module})
            except RuntimeError as exc:
                assert str(exc) == "DDA_IMPORT_FORBIDDEN"
            else:
                raise AssertionError("DDA import guard was not exercised")
        try:
            (root / "dda_traces").mkdir()
        except RuntimeError as exc:
            assert str(exc) == "DDA_TRACE_IO_FORBIDDEN"
        else:
            raise AssertionError("DDA trace guard was not exercised")
        assert len(attempted_imports) == 2
        assert len(attempted_traces) == 1
        assert not (root / "dda_traces").exists()
        print(json.dumps({"receipt_count": len(records), "dda_trace_emitted": False}))
        """
    )
    result = subprocess.run(
        [sys.executable, "-B", "-c", script, str(repository), str(tmp_path)],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert json.loads(result.stdout) == {
        "receipt_count": 4,
        "dda_trace_emitted": False,
    }


def test_stage_driver_letter_tape(tmp_path):
    driver = StageDriver(tmp_path / "job")
    # Completed stages across pipeline
    stages = [
        ("stage_0_redteam", "COMPLETED", "C"),
        ("stage_1_improver", "COMPLETED", "E"),
        ("stage_2_adversary", "COMPLETED", "R"),
        ("stage_3_proof_signoff", "COMPLETED", "I"),
        ("stage_4_release_preflight", "COMPLETED", "D"),
        ("stage_5_build_public_object", "COMPLETED", "I"),
        ("stage_omega_omc", "COMPLETED", "T"),
    ]
    for sid, status, expected_letter in stages:
        receipt = StageReceipt.issue(
            job_id="job1",
            stage_id=sid,
            status=status,
            result_token="ok",
        )
        driver.append_receipt(receipt)

    assert driver.letter_tape() == "CERIDIT"
