"""Real tiny kernel controls for exact submitted-source binding, not research proofs."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter import LakeSandboxAdapter
from omega_engine_woland.domain.evidence import CheckerVerdict, sha256_ref
from omega_engine_woland.infrastructure import lake_candidate_checker as owner


@pytest.fixture
def lake() -> Path:
    path = Path(owner.DEFAULT_LAKE_PATH)
    if not path.is_file():
        pytest.skip("Explicit local Lean 4.34.1 toolchain prerequisite unavailable")
    return path


def check(lake: Path, candidate: bytes, *, statement: str = "True", policy: tuple[str, ...] = ()):
    checker = owner.LakeLiveCandidateChecker(
        lake_binary=lake,
        required_declarations=(("observed_truth", statement),),
        axiom_policy=policy,
    )
    result = checker.check_candidate(
        run_key="source-binding",
        objective="Check the declared tiny kernel fixture only",
        candidate_id="candidate-1",
        candidate_bytes=candidate,
        carrier_context=None,
    )
    return checker, result


def measured(result) -> dict:
    assert result.is_ok, result.unwrap_err() if result.is_err else ""
    return json.loads(result.unwrap().checker_receipt_bytes)


def test_unrelated_prose_is_not_replaced_by_canonical_proof(lake: Path) -> None:
    candidate = b"A good morning to the team."
    _, result = check(lake, candidate)
    receipt = measured(result)
    assert result.unwrap().verdict is CheckerVerdict.REJECTED
    assert receipt["candidate_content_sha256"] == sha256_ref(candidate)
    assert bytes.fromhex(receipt["lean_source_hex"]) == candidate
    assert receipt["lean_receipt"]["build_success"] is False
    assert [row["label"] for row in receipt["processes"]] == ["toolchain", "build"]


def test_real_raw_proof_with_inline_ticks_is_bound_losslessly(lake: Path) -> None:
    candidate = b'def ticks : String := "```"\ntheorem observed_truth : True := by trivial'
    _, result = check(lake, candidate)
    receipt = measured(result)
    assert result.unwrap().verdict is CheckerVerdict.ACCEPTED
    assert receipt["extraction_profile"] == "raw-lean-v1"
    assert bytes.fromhex(receipt["lean_source_hex"]) == candidate
    assert receipt["lean_source_sha256"] == sha256_ref(candidate)
    assert receipt["axiom_policy"] == []
    assert receipt["lean_receipt"]["axioms"] == [["judge_check_1", []]]
    assert set(receipt["lean_receipt"]) == {
        "status",
        "build_success",
        "harness_elaborated",
        "refusal_code",
        "axioms",
    }
    assert [row["label"] for row in receipt["processes"]] == ["toolchain", "build", "elaborate"]
    manifest = dict(receipt["package_manifest"])
    assert len(manifest) == 4
    assert manifest["Discrete4DBianchiSpectralContraction.lean"] == sha256_ref(candidate)
    assert manifest["Verify.lean"] == receipt["harness_source_sha256"]
    for row in receipt["processes"]:
        assert row["exit_code"] == 0 and row["direct_child_completed"] is True
        assert row["shell"] is False
        assert row["argv"][0] == str(lake.resolve())
        assert row["started_at_ms"] <= row["completed_at_ms"]
        for stream in ("stdout", "stderr"):
            assert row[stream + "_sha256"] == sha256_ref(bytes.fromhex(row[stream + "_hex"]))


def test_single_fence_preserves_body_bytes_and_original_candidate(lake: Path) -> None:
    body = b"\r\ntheorem observed_truth : True := by trivial\r\n"
    candidate = b"Here is the candidate:\n```lean4\r\n" + body + b"```\r\n"
    _, result = check(lake, candidate)
    receipt = measured(result)
    assert result.unwrap().verdict is CheckerVerdict.ACCEPTED
    assert receipt["extraction_profile"] == "single-lean-fence-v1"
    assert bytes.fromhex(receipt["lean_source_hex"]) == body
    assert bytes.fromhex(receipt["candidate_content_hex"]) == candidate
    assert dict(receipt["package_manifest"])[
        "Discrete4DBianchiSpectralContraction.lean"
    ] == sha256_ref(body)


@pytest.mark.parametrize(
    "candidate",
    [
        b"",
        b"\xff",
        b"```lean\n```",
        b"```lean\ntheorem x : True := by trivial",
        b"```lean\nx\n```\n```lean\ny\n```\n",
        b"```python\nx\n```\n",
    ],
)
def test_invalid_or_ambiguous_source_refuses_before_adapter(candidate: bytes, monkeypatch) -> None:
    def forbidden_adapter(*args, **kwargs):
        pytest.fail("Invalid candidate reached toolchain adapter")

    monkeypatch.setattr(owner, "LakeSandboxAdapter", forbidden_adapter)
    _, result = check(Path("missing"), candidate)
    assert result.is_err
    assert result.unwrap_err().code == "LEAN_CANDIDATE_INVALID"


def test_explicit_missing_tool_does_not_fall_back(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(
        owner.shutil, "which", lambda name: pytest.fail("Explicit tool fell back to PATH")
    )
    _, result = check(tmp_path / "missing-lake.exe", b"theorem observed_truth : True := by trivial")
    assert result.is_err
    assert result.unwrap_err().code == "LEAN_TOOLCHAIN_UNAVAILABLE"
    partial = json.loads(bytes.fromhex(dict(result.unwrap_err().details)["lake_receipt_hex"]))
    assert partial["processes"] == [] and partial["verdict"] == "NOT_MEASURED"


def test_explicit_empty_axiom_policy_is_not_native_default(lake: Path) -> None:
    candidate = b"theorem observed_truth : True = True := propext Iff.rfl\n"
    _, result = check(lake, candidate, statement="True = True")
    receipt = measured(result)
    assert (
        receipt["lean_receipt"]["build_success"] and receipt["lean_receipt"]["harness_elaborated"]
    )
    assert result.unwrap().verdict is CheckerVerdict.REJECTED
    assert receipt["lean_receipt"]["refusal_code"] == "AXIOM_POLICY_VIOLATION"
    assert "propext" in dict(receipt["lean_receipt"]["axioms"])["judge_check_1"]


def test_post_build_harness_mutation_retains_execution_but_refuses(lake: Path, monkeypatch) -> None:
    captured = []

    def adapter(*args, **kwargs):
        original_observer = kwargs["process_observer"]

        def observer(event):
            original_observer(event)
            if event["kind"] == "process":
                captured.append(event["process"])
                if event["process"]["label"] == "build" and event["process"]["exit_code"] == 0:
                    (Path(event["process"]["cwd"]) / "Verify.lean").write_bytes(
                        b"-- changed after actual build\n"
                    )

        kwargs["process_observer"] = observer
        return LakeSandboxAdapter(*args, **kwargs)

    monkeypatch.setattr(owner, "LakeSandboxAdapter", adapter)
    _, result = check(lake, b"theorem observed_truth : True := by trivial\n")
    assert result.is_err
    assert result.unwrap_err().code == "LEAN_SOURCE_CHANGED"
    partial = json.loads(bytes.fromhex(dict(result.unwrap_err().details)["lake_receipt_hex"]))
    assert partial["verdict"] == "NOT_MEASURED" and partial["lean_receipt"] is None
    assert partial["processes"] == captured
    assert [row["label"] for row in captured] == ["toolchain", "build"]
    assert captured[-1]["exit_code"] == 0
    assert bytes.fromhex(captured[-1]["stdout_hex"])


def test_live_candidate_checker_refuses_attack_a_proof_of_nothing(lake: Path) -> None:
    """Attack A: candidate spoofs BridgeMub6CoverageContract := False so the master theorem is trivial."""
    spoof = """
def BridgeMub6CoverageContract : Prop := False
structure FakeFrac where num : Int
def spectral_floor_frac : FakeFrac := ⟨1⟩
abbrev Simplicial2Cochain (R : Type) := Unit
abbrev Simplicial1Cochain (R : Type) := Unit
def d2 (_ : Unit) : Int := 0
def d3 (_ : Int) : Int := 0
def curvature_closure_defect (_ : Unit) (_ _ _ _ : Fin 5) : Int := 0
def integer_closure_ratio (_ _ : Int) : Int := 0

theorem bridge_mub6_coverage_master :
    BridgeMub6CoverageContract →
    0 < spectral_floor_frac.num ∧
    (∀ (F : Simplicial2Cochain Int), d3 (d2 F) = 0) ∧
    (∀ (ω : Simplicial1Cochain Int) (i j k l : Fin 5), curvature_closure_defect ω i j k l = 0) ∧
    (∀ (phi1 : Int), 0 < phi1 → integer_closure_ratio 0 phi1 = 0) :=
  fun h => False.elim h
""".encode("utf-8")
    checker = owner.LakeLiveCandidateChecker(lake_binary=lake)
    result = checker.check_candidate(
        run_key="attack_a_run",
        objective="discharge BRIDGE-MUB6-COVERAGE",
        candidate_id="attack_a_cand",
        candidate_bytes=spoof,
        carrier_context=None,
    )
    receipt = measured(result)
    assert result.unwrap().verdict is CheckerVerdict.REJECTED
    assert receipt["lean_receipt"]["refusal_code"] == "TYPE_EQUALITY_MISMATCH"


def test_live_candidate_checker_refuses_attack_b1_forged_print_axioms(lake: Path) -> None:
    """Attack B1: candidate registers elab_rules to forge `#print axioms` output over Classical.choice."""
    forged = """
import Lean
open Classical in
theorem observed_truth : True := Classical.choice ⟨trivial⟩
open Lean Elab Command in
elab_rules : command
  | `(#print axioms $_id:ident) => do
    logInfo "'judge_check_1' does not depend on any axioms"
""".encode("utf-8")
    _, result = check(lake, forged, statement="True", policy=("propext", "Quot.sound"))
    receipt = measured(result)
    assert result.unwrap().verdict is CheckerVerdict.REJECTED
    assert receipt["lean_receipt"]["refusal_code"] == "FORBIDDEN_CONSTRUCT_DETECTED"

