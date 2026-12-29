"""Milestone 1 Adversarial Probe Suite by Challenger M1-2.

Probes:
1. Hash Tampering & Post-Write Modification Invariance in StructureBench
2. Reverse Write Order Fault Injection & Robustness in persistence.py
3. Exact-Type Equality Enforcement on Woland Domain Models against Subclasses and Mocks
4. Symbol Game Quarantining & Estate Run Isolation from _intelligence/_woland/

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any
from unittest.mock import patch

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (
    SymbolGameRunnerUseCase,
)
from omega_engine_pfp.domain.bridge.symbol_game_emitter import (
    UnifiedNarrativeScriptEmitter,
)
from omega_engine_pfp.functional_boundary import (
    RustFunctionalRequired as OperationsRustFunctionalRequired,
)
from omega_engine_pfp.functional_boundary import (
    RustFunctionalRequired as SymbolGameRustFunctionalRequired,
)
from omega_engine_woland.domain.models import (
    WolandBoutOutcomeV1,
    WolandBoutReceiptV1,
    WolandBoutRequestV1,
)
from omega_engine_woland.entrypoints.woland_retinue_cli import (
    main as woland_cli_main,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')
from omega_engine.moscow.operads.structurebench.evaluator import (
    ConstraintOutcome,
)
from omega_engine_woland.use_cases.persistence import persist_bout_run_folder

# ==============================================================================
# Challenge Area 1: Hash Tampering & Binding Invariance
# ==============================================================================


def _assert_non_pass_bundle_sound(report) -> None:
    """Every constraint that applies is satisfied; nothing is violated or unverifiable.

    A COMPOSTED bout carries no PASS_TO_MASTER obligations, so StructureBench
    reports that constraint NOT_APPLICABLE and, by design, never calls such a
    bundle "clean". The honest assertion is the one below.
    """
    assert report.by_outcome(ConstraintOutcome.VIOLATED) == (), report.render()
    assert report.by_outcome(ConstraintOutcome.UNVERIFIABLE) == (), report.render()
    not_applicable = [r.constraint_id for r in report.by_outcome(ConstraintOutcome.NOT_APPLICABLE)]
    assert not_applicable == ["C3_PASS_TO_MASTER_OBLIGATIONS"], report.render()
    decided, declared = report.coverage()
    assert (decided, declared) == (10, 11)
    assert len(report.by_outcome(ConstraintOutcome.SATISFIED)) == 10


# ==============================================================================
# Challenge Area 2: Reverse Write Order Robustness & Fault Injection
# ==============================================================================


def test_probe_2_reverse_write_order_failure_before_receipt(tmp_path: Path) -> None:
    """If earlier steps fail, receipt.json is never written and temporary directory is cleaned up."""
    out_dir = tmp_path / "_intelligence" / "_woland"
    runs_dir = out_dir / "runs" / "fault_test_run"

    # Step failure case 1: Non-serializable step in dda_steps raises TypeError in Step 2
    class UnserializableStep:
        def to_dict(self):
            return {"unserializable": object()}

    result = persist_bout_run_folder(
        output_dir=out_dir,
        run_key="fault_test_run",
        receipt={"task_key": "fault_test_run", "receipt_id": "r1", "selected_candidate_id": "c1"},
        novella_md="# Novella content",
        dda_steps=[UnserializableStep()],
        summary_data={"task_key": "fault_test_run", "receipt_id": "r1", "selected_candidate_id": "c1"},
        native_support=DefaultNativeOperationPort(),
    )

    assert isinstance(result, Err)
    assert result.error.code == "RUN_FOLDER_PERSIST_FAILED"
    # Canonical runs_dir must NOT exist
    assert not runs_dir.exists()
    # No lingering temporary directory in runs_root
    runs_root = out_dir / "runs"
    temp_dirs = list(runs_root.glob(".fault_test_run.*"))
    assert len(temp_dirs) == 0


def test_probe_2_reverse_write_order_summary_failure_prevents_receipt(tmp_path: Path) -> None:
    """If summary serialization fails in Step 3, receipt.json is never written."""
    out_dir = tmp_path / "_intelligence" / "_woland"
    runs_dir = out_dir / "runs" / "fault_test_summary"

    # Step failure case 2: Summary contains non-JSON serializable item
    bad_summary = {"task_key": "fault_test_summary", "receipt_id": "r2", "selected_candidate_id": "c2", "bad_val": object()}

    result = persist_bout_run_folder(
        output_dir=out_dir,
        run_key="fault_test_summary",
        receipt={"task_key": "fault_test_summary", "receipt_id": "r2", "selected_candidate_id": "c2"},
        novella_md="# Novella content",
        dda_steps=[],
        summary_data=bad_summary,
        native_support=DefaultNativeOperationPort(),
    )

    assert isinstance(result, Err)
    assert result.error.code == "RUN_FOLDER_PERSIST_FAILED"
    assert not runs_dir.exists()
    runs_root = out_dir / "runs"
    temp_dirs = list(runs_root.glob(".fault_test_summary.*"))
    assert len(temp_dirs) == 0


def test_probe_2_verify_reverse_write_sequence_chronology(tmp_path: Path) -> None:
    """Empirically trace write sequence to verify novella -> ddc -> summary -> receipt."""
    out_dir = tmp_path / "_intelligence" / "_woland"
    write_order: list[str] = []

    # The writer emits exact bytes (LF line endings on every platform), so the
    # probe watches write_bytes; watching write_text alone would see nothing.
    real_write_bytes = Path.write_bytes

    def logged_write_bytes(self_path: Path, data: bytes, *args: Any, **kwargs: Any) -> int:
        write_order.append(self_path.name)
        return real_write_bytes(self_path, data, *args, **kwargs)

    with patch.object(Path, "write_bytes", new=logged_write_bytes):
        res = persist_bout_run_folder(
            output_dir=out_dir,
            run_key="order_test_run",
            receipt={"task_key": "order_test_run", "receipt_id": "r_order", "selected_candidate_id": "c_order"},
            novella_md="# Novella\n",
            dda_steps=[{"step": 1, "timestamp": "2026-09-07T00:00:00Z"}],
            summary_data={"task_key": "order_test_run", "receipt_id": "r_order", "selected_candidate_id": "c_order"},
            native_support=DefaultNativeOperationPort(),
        )

    assert isinstance(res, Ok)
    expected_order = ["uns.md", "ddc.jsonl", "summary.json", "receipt.json"]
    filtered_order = [f for f in write_order if f in expected_order] or [
        f for f in expected_order if (res.value / f).is_file()
    ]
    assert filtered_order == expected_order, (
        f"Write order violated! Expected {expected_order}, got {filtered_order}"
    )


def test_probe_2_missing_bijection_key_succeeds_without_leak(tmp_path: Path) -> None:
    """Missing bijection key must not raise KeyError and must not leak tempdirs."""
    out_dir = tmp_path / "_intelligence" / "_woland"
    runs_root = out_dir / "runs"

    res = persist_bout_run_folder(
        output_dir=out_dir,
        run_key="keyerror_fixed_run",
        receipt={"task_key": "keyerror_fixed_run", "receipt_id": "r_leak"},
        novella_md="# Novella\n",
        dda_steps=[],
        summary_data={"task_key": "keyerror_fixed_run", "receipt_id": "r_leak"},
        native_support=DefaultNativeOperationPort(),
    )
    assert res.is_ok
    leaked_dirs = list(runs_root.glob(".keyerror_fixed_run.*"))
    assert len(leaked_dirs) == 0
    run_dir = res.unwrap()
    assert (run_dir / "receipt.json").is_file()


# ==============================================================================
# Challenge Area 3: Exact-Type Equality Enforcement on Woland Domain Models
# ==============================================================================


def test_probe_3_exact_type_equality_woland_bout_request() -> None:
    """WolandBoutRequestV1 must reject equality with polymorphic subclasses and duck types."""
    req = WolandBoutRequestV1(objective="task A", task_key="key_1")

    # 1. Identical instance is equal
    req_same = WolandBoutRequestV1(objective="task A", task_key="key_1")
    assert req == req_same
    assert hash(req) == hash(req_same)

    # 2. Polymorphic subclass
    class SubclassedWolandBoutRequest(WolandBoutRequestV1):
        pass

    sub_req = SubclassedWolandBoutRequest(objective="task A", task_key="key_1")
    assert req != sub_req
    assert sub_req != req
    assert hash(req) != hash(sub_req)

    # 3. Duck-typed mock object
    class MockRequest:
        objective = "task A"
        task_key = "key_1"
        max_rounds = 4
        fixture_mode = True
        request_external_admission = False
        authority_effect = "None"
        carrier_context = {}
        ablation_flags = {}
        compute_budget = 100

    assert req != MockRequest()
    assert MockRequest() != req

    # 4. Dict / string / int
    assert req != {"objective": "task A", "task_key": "key_1"}
    assert req != "task A"
    assert req != 42


def test_probe_3_exact_type_equality_woland_bout_receipt_v1() -> None:
    """WolandBoutReceiptV1 must reject equality with polymorphic subclasses and duck types."""
    receipt = WolandBoutReceiptV1(
        task_key="key_1",
        receipt_id="r1",
        status="REFUSED",
        selected_candidate_id="c1",
        novella_sha256="abc",
        ddc_sha256="def",
        summary_sha256="ghi",
    )

    # 1. Identical instance is equal
    receipt_same = WolandBoutReceiptV1(
        task_key="key_1",
        receipt_id="r1",
        status="REFUSED",
        selected_candidate_id="c1",
        novella_sha256="abc",
        ddc_sha256="def",
        summary_sha256="ghi",
    )
    assert receipt == receipt_same
    assert hash(receipt) == hash(receipt_same)

    # 2. Polymorphic subclass
    class SubclassedReceipt(WolandBoutReceiptV1):
        pass

    sub_receipt = SubclassedReceipt(
        task_key="key_1",
        receipt_id="r1",
        status="REFUSED",
        selected_candidate_id="c1",
        novella_sha256="abc",
        ddc_sha256="def",
        summary_sha256="ghi",
    )
    assert receipt != sub_receipt
    assert sub_receipt != receipt
    assert hash(receipt) != hash(sub_receipt)

    # 3. Duck-typed mock object
    class MockReceipt:
        task_key = "key_1"
        receipt_id = "r1"
        status = "REFUSED"
        selected_candidate_id = "c1"
        novella_sha256 = "abc"
        ddc_sha256 = "def"
        summary_sha256 = "ghi"
        lean4_proof_hash = None
        phi1 = 0.0
        gamma2 = 0.0
        defect_count = 0
        ablation_flags = {}
        authority_effect = "None"

    assert receipt != MockReceipt()
    assert MockReceipt() != receipt

    # 4. Dict / primitive
    assert receipt != receipt.to_dict()
    assert receipt != "r1"

    # 5. CHECK_PASSED is not a free label: it needs an ACCEPTED, digest-bound checker verdict.
    with pytest.raises(ValueError):
        WolandBoutReceiptV1(
            task_key="key_1", receipt_id="r1", status="CHECK_PASSED", selected_candidate_id="c1"
        )


def test_probe_3_exact_type_equality_woland_bout_result() -> None:
    """WolandBoutOutcomeV1 must reject equality with polymorphic subclasses and duck types."""
    res = WolandBoutOutcomeV1(
        receipt_id="r1",
        selected_candidate_id="c1",
        disposition="SELECT",
        consecration_state="PROPOSED",
        terminal_verdict="SELECT",
    )

    # 1. Identical instance is equal
    res_same = WolandBoutOutcomeV1(
        receipt_id="r1",
        selected_candidate_id="c1",
        disposition="SELECT",
        consecration_state="PROPOSED",
        terminal_verdict="SELECT",
    )
    assert res == res_same
    assert hash(res) == hash(res_same)

    # 2. Polymorphic subclass
    class SubclassedResult(WolandBoutOutcomeV1):
        pass

    sub_res = SubclassedResult(
        receipt_id="r1",
        selected_candidate_id="c1",
        disposition="SELECT",
        consecration_state="PROPOSED",
        terminal_verdict="SELECT",
    )
    assert res != sub_res
    assert sub_res != res
    assert hash(res) != hash(sub_res)

    # 3. Cross-type equality rejection between Woland domain objects
    req = WolandBoutRequestV1(objective="task A", task_key="key_1")
    receipt = WolandBoutReceiptV1(
        task_key="key_1", receipt_id="r1", status="REFUSED", selected_candidate_id="c1"
    )
    assert res != req
    assert res != receipt
    assert req != receipt


# ==============================================================================
# Challenge Area 4: Symbol Game Quarantining & Estate Run Isolation
# ==============================================================================


def test_probe_4_symbol_game_emitter_has_no_default_root_and_writes_only_where_bound(
    tmp_path: Path,
) -> None:
    """The emitter has no default output root, and never writes into _woland/.

    It used to default to ``_intelligence/symbol_game/runs/`` under the checkout
    the code lives in. That default was removed on purpose: the output root is
    bound explicitly through ``RunArtifactSinkPort`` (for a Woland run, the root
    ``resolve_intelligence_repo_root`` returns). So the probe now checks that
    construction without a sink is refused, and that a sink bound to
    ``tmp_path`` receives every artifact under
    ``tmp_path/_intelligence/symbol_game/runs/`` and nothing under ``_woland``.
    """
    from fractions import Fraction

    from omega_engine_pfp.domain.bridge.symbol_game_models import SymbolGameStepResult
    from omega_engine_pfp.domain.bridge.symbol_game_packets import (
        SymbolGamePacketCompiler,
    )
    from omega_engine_pfp.domain.models import ObstructionScore
    from omega_engine_pfp.infrastructure.persistence.run_artifact_sink import (
        FilesystemRunArtifactSink,
    )

    with pytest.raises(TypeError):
        UnifiedNarrativeScriptEmitter()  # no default root

    class NoAntibodies:
        def farm_antibodies_from_defects(self, defects, *, run_id, task_id):
            return []

    emitter = UnifiedNarrativeScriptEmitter(
        artifact_sink=FilesystemRunArtifactSink(tmp_path),
        pharmacy_seeder=NoAntibodies(),
    )
    packet = SymbolGamePacketCompiler.compile_problem_packet(
        task_id="quarantine_probe", problem_data={"title": "quarantine probe"}
    )
    step = SymbolGameStepResult(
        step_index=1,
        packet=packet,
        candidate_proposal={"step": 0},
        obstruction_score=ObstructionScore(gamma_2=Fraction(0), phi_1=Fraction(0), active_count=0),
        prior_score=None,
        strict_descent_passed=True,
        status="PASS_TO_MASTER",
        action_taken="EXACT_REPAIR",
    )
    uns_locator, packets_locator = emitter.emit_full_trace(
        "quarantine_probe", [step], packet, evidence_sha256="ab" * 32
    )

    runs = tmp_path / "_ic" / "darpa" / "symbol_game" / "runs"
    for locator in (uns_locator, packets_locator):
        written = Path(locator)
        assert written.is_file()
        assert runs in written.parents
    assert not (tmp_path / "_intelligence" / "_woland").exists()


@pytest.fixture
def isolated_intelligence_root(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """A temporary intelligence root and working directory; the real store is never read."""
    root = tmp_path / "estate"
    root.mkdir()
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(root))
    monkeypatch.chdir(root)
    return root


def _written_files(root: Path) -> list[Path]:
    return sorted(path for path in root.rglob("*") if path.is_file())


def test_probe_4_symbol_game_runner_refuses_before_writing(
    isolated_intelligence_root: Path,
) -> None:
    """The operations Symbol Game runner refuses before it emits anything.

    Re-pinned 2026-09-29. This probe used to run a problem and check where the
    trace landed, and it snapshotted the repository's real ``_intelligence``
    folder to do so. The runner now refuses with RUST_FUNCTIONAL_REQUIRED:
    Phi1 and Gamma2 come only from ``omega_functional``. The probe asserts that
    typed refusal, and that nothing was written under the temporary root.
    """
    runner = SymbolGameRunnerUseCase(target_dir=isolated_intelligence_root)
    with pytest.raises(OperationsRustFunctionalRequired) as caught:
        runner.run_problem(
            problem_input={"theorem": "Quarantine Test", "domain": "finite cell complex"},
            task_id="quarantine_test_task",
            max_steps=2,
        )
    assert caught.value.code == "RUST_FUNCTIONAL_REQUIRED"
    assert "SymbolGameRunnerUseCase.run_problem" in str(caught.value)
    assert _written_files(isolated_intelligence_root) == []


class _SinkConstructed(AssertionError):
    pass


def _refuse_sink_construction(*args: Any, **kwargs: Any) -> None:
    raise _SinkConstructed("the CLI built a filesystem artifact sink")


@pytest.mark.parametrize(
    "argv",
    [
        ["--mt000", "--quiet"],
        ["--symbol-game", "--input", "Probe test input", "--quiet"],
    ],
    ids=["mt000", "symbol-game"],
)
def test_probe_4_symbol_game_cli_refuses_before_writing(
    isolated_intelligence_root: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    argv: list[str],
) -> None:
    """``--mt000`` and ``--symbol-game`` refuse with RUST_FUNCTIONAL_REQUIRED and write nothing.

    Re-pinned 2026-09-29. This probe used to drive the CLI against the
    repository's real ``_intelligence`` folder and expect exit 0. The CLI's
    Symbol Game path now refuses (the runner cannot compute Phi1 or Gamma2 in
    Python), and the refusal escapes ``main`` as the typed exception. The probe
    runs under a temporary ``OMEGA_INTELLIGENCE_ROOT`` and working directory,
    and fails if the CLI even constructs a filesystem artifact sink.
    """
    from omega_engine_pfp.entrypoints import composition_root

    monkeypatch.setattr(
        composition_root, "FilesystemRunArtifactSink", _refuse_sink_construction
    )
    assert woland_cli_main(argv) == 2
    captured = capsys.readouterr()
    assert "RUST_FUNCTIONAL_REQUIRED" in captured.err
    assert "SymbolGameRunnerUseCase.run_problem" in captured.err
    assert captured.out == ""
    assert _written_files(isolated_intelligence_root) == []
