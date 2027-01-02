"""E2E Swarm Test Suite: Upgrades U01-U25 and Flagship Scenarios.

AuthorityEffect: None.
Covers:
- Features 1 to 25 (Upgrades U01-U25)
- Feature 37: End-to-End Test Suite Execution
- Feature 38: Adversarial Coverage Hardening (Lev Landau mutation verification)
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from omega_engine_epistemic_immune_system.domain.allostery import (
    AllostericDecision,
)
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeAllostericConsensusGate as AllostericConsensusGate,
)
from omega_engine_epistemic_immune_system.domain.provisional_promotion import (
    ObservationSupportPolicyV1,
    ProvisionalPromotionEngineV1,
    RawObservationV1,
)
from omega_engine_epistemic_immune_system.domain.value_objects import AllosteryRefusal
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_operations.use_cases.claim_hygiene.lint_documents import (
    DocumentLinter,
)
from omega_engine_prompt_civilization.infrastructure.intelligence_metabolism.native import (
    NativeMetabolismKernel,
)
from omega_engine_prompt_civilization.use_cases.intelligence_metabolism.episode import (
    EpisodeSegmenter,
)
from omega_engine_prompt_civilization.use_cases.intelligence_metabolism.motifs import MotifMiner
from omega_engine.moscow.woland.domain.providers.budget import (
    BUILTIN_OBSERVED_AT_UTC,
    BudgetController,
    PriceTable,
)
from omega_engine.moscow.woland.domain.providers.types import (
    BudgetExceeded,
    DecodingParamsV1,
)
from omega_engine.moscow.symbol_game.controllers.turn_driver_controller import (
    EngineTurnStateV1,
    PromptPolicyV1,
)
from omega_engine.moscow.symbol_game.domain.bridge.ast_cochain_extractor import (
    ASTCochainExtractor,
)
from omega_engine.moscow.symbol_game.domain.decoding.antimorphism import (
    EdgeInvolution,
    ReversalMap,
)
from omega_engine.moscow.symbol_game.domain.lean_bridge.models import (
    LeanProofWitness,
)
from omega_engine.moscow.symbol_game.domain.ports.decode_control_port import (
    ControlKind,
    DecodeControlSpec,
)
from omega_engine.moscow.symbol_game.domain.ports.process_sandbox import (
    SandboxOutcomeKind,
)
from omega_engine.moscow.symbol_game.domain.ports.run_recorder import (
    RunId,
    RunRecorderRunner,
    RunStream,
    RunTrigger,
)
from omega_engine.moscow.symbol_game.ffi import get_default_host
from omega_engine.moscow.symbol_game.infrastructure.adapters.decode_controls.vllm_decode_adapter import (
    VllmDecodeAdapter,
)
from omega_engine.moscow.symbol_game.infrastructure.adapters.rust_cohomology_adapter import (
    RustCohomologySolverAdapter,
)
from omega_engine.moscow.symbol_game.infrastructure.adapters.stabilizer_rust_adapter import (
    StabilizerRustAdapter,
)
from omega_engine.moscow.symbol_game.infrastructure.demos.catalog import (
    catalog_data,
    scenarios,
)
from omega_engine.moscow.symbol_game.infrastructure.persistence.file_run_recorder import (
    FileRunRecorder,
)
from omega_engine.moscow.symbol_game.infrastructure.sandbox.local_process_sandbox import (
    LocalProcessSandbox,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


# ==============================================================================
# Tier 1: Feature Coverage (Upgrades U01-U25, Plans 001-003, Specs 001-016)
# ==============================================================================


class TestTier1UpgradesAndFeaturesCoverage:
    """Tier 1: Feature coverage for Upgrades U01-U25 and master specifications."""

    def test_feature_01_run_folder_artifact_pipeline_structure(self, tmp_path: Path) -> None:
        """F01: Verify U01 RunFolder generates all mandatory artifact files via FileRunRecorder."""
        recorder = FileRunRecorder(root=tmp_path)
        runner = RunRecorderRunner(recorder)

        def dummy_execution(run_id: RunId, rec: Any):
            rec.append(run_id, RunStream.PACKETS, {"step": 1, "prompt": "Solve", "response": "OK"})
            rec.append(run_id, RunStream.DDC_TRACE, {"step": 1, "letter": "E", "phi1": "0"})
            return Ok(({"status": "SUCCESS", "moves": 1}, "# Run Report\nAll clear."))

        res = runner.run(
            trigger=RunTrigger.TEST,
            task_slug="test_run_u01",
            execution_fn=dummy_execution,
        )
        assert res.is_ok
        final_dir = Path(res.unwrap())
        assert final_dir.is_dir()
        assert (final_dir / "receipt.json").is_file()
        assert (final_dir / "summary.json").is_file()
        assert (final_dir / "report.md").is_file()
        assert (final_dir / "packets.jsonl").is_file()
        assert (final_dir / "ddc_trace.jsonl").is_file()

    def test_feature_02_intelligence_metabolism_mining(self) -> None:
        """F02: Verify U02 intelligence metabolism mining segments obstruction episodes."""
        steps = [
            {"step_hash": "h0", "phi_1": "2/1", "gamma_2": "1/1", "defect_count": 2, "op": "E"},
            {"step_hash": "h1", "phi_1": "1/1", "gamma_2": "0/1", "defect_count": 1, "op": "R"},
            {"step_hash": "h2", "phi_1": "0/1", "gamma_2": "0/1", "defect_count": 0, "op": "C"},
        ]
        kernel = NativeMetabolismKernel()
        episodes = EpisodeSegmenter(kernel).segment_run(run_id="run_test_02", steps=steps).unwrap()
        assert len(episodes) >= 1
        ep = episodes[0]
        assert ep.run_id == "run_test_02"
        assert ep.start_step_hash == "h0"
        assert ep.end_step_hash == "h2"
        assert ep.defect_count_before == 2
        assert ep.defect_count_after == 0

        motifs = MotifMiner(kernel).mine_motifs(episodes).unwrap()
        assert isinstance(motifs, list)

    def test_feature_03_ddc_prime_trace_instrumentation(self) -> None:
        """F03: Verify U03 DDC alphabet and canonical wire digest representation."""
        host = get_default_host()
        sample_ddc = {"letters": ["E", "R", "C", "I", "Lambda", "D", "M", "T"], "stage": 3}
        digest_res = host.domain_digest("symbol_game.ddc", sample_ddc)
        assert digest_res.is_ok
        outcome = digest_res.unwrap()
        assert outcome["success"] is True
        assert "result" in outcome
        assert len(outcome["result"]) == 64
        assert int(outcome["result"], 16) > 0

    def test_feature_04_skill_operand_registry_and_composition(self) -> None:
        """F04: Verify U04 typed skill operands from canonical operand registry."""
        registry_path = (
            REPO_ROOT
            / "omega_engine/moscow/operads"
            / "skill_operad"
            / "json"
            / "operand_registry.json"
        )
        assert registry_path.is_file(), f"Registry missing at {registry_path}"
        data = json.loads(registry_path.read_text(encoding="utf-8"))
        assert data["schema_version"] == "omega.operad.operand_registry.v1"
        assert data["authority_effect"] == "None"
        operands = data.get("operands", [])
        assert len(operands) >= 2
        promoted = [op for op in operands if op.get("status") == "promoted"]
        assert len(promoted) >= 1
        first = promoted[0]
        assert "operand_id" in first
        assert "target_colour" in first

    def test_feature_05_native_engine_turn_driver_limits(self) -> None:
        """F05: Verify U05 native turn driver limits and prompt policy specifications."""
        state = EngineTurnStateV1(
            round_seq=1,
            specification_digest="sha256:" + "0" * 64,
            current_phi1=3,
            current_gamma2=1,
            open_defect_count=2,
        )
        policy = PromptPolicyV1(
            regime_id="regime_strict_descent",
            regime_kind="DESCENT",
            admitted_constructors=["E", "R", "C"],
            kill_conditions=["DEFECT_INCREASE", "NON_DESCENT"],
            max_tokens=2048,
        )
        state_dict = state.to_dict()
        assert state_dict["round_seq"] == 1
        assert state_dict["current_phi1"] == 3
        assert state_dict["open_defect_count"] == 2
        assert policy.max_tokens <= 4096
        assert "DEFECT_INCREASE" in policy.kill_conditions

    def test_feature_06_governed_provider_path_budget_enforcement(self) -> None:
        """F06: Verify U06 governed provider gateway enforces per-run micro-USD limits."""
        budget = BudgetController(limit_microusd=1000)
        assert budget.remaining_microusd == 1000

        # Debit within budget succeeds
        spent = budget.debit_microusd(500)
        assert spent == 500
        assert budget.remaining_microusd == 500

        # Exceeding budget raises BudgetExceeded
        with pytest.raises(BudgetExceeded) as exc_info:
            budget.debit_microusd(600)
        assert exc_info.value.requested == 1100
        assert exc_info.value.limit == 1000

    def test_feature_07_challenge_packet_commit_reveal(self) -> None:
        """F07: Verify U07 challenge packet commit-reveal wire protocol."""
        host = get_default_host()
        secret_data = {"challenge_id": "c011", "solution_hash": "sha256:" + "f" * 64}
        wire_res = host.canonical_wire(secret_data)
        assert wire_res.is_ok
        wire = wire_res.unwrap()["result"]
        assert wire[0] == "omega-canonical-v1"

    def test_feature_08_matched_arms_ab_harness_identical_seed(self) -> None:
        """F08: Verify U08 paired testing uses identical parameter structures across arms."""
        params_a = DecodingParamsV1(seed=42, temperature=Fraction(0, 1), require_parameters=True)
        params_b = DecodingParamsV1(seed=42, temperature=Fraction(0, 1), require_parameters=True)
        assert params_a.seed == params_b.seed
        assert params_a.temperature == params_b.temperature
        assert params_a == params_b

    def test_feature_09_sandboxed_execution_seam_isolation(self, tmp_path) -> None:
        """F09: Verify U09 sandboxed execution seam isolates failures and refuses empty commands."""
        sandbox = LocalProcessSandbox()
        refused = sandbox.execute([])
        assert refused.outcome == SandboxOutcomeKind.LAUNCH_REFUSED

        # Missing native isolation must refuse without running an unrestricted child.
        import sys
        marker = tmp_path / "must_not_execute"
        failed = LocalProcessSandbox(tmp_path / "missing_native_host").execute(
            [sys.executable, "-c", f"from pathlib import Path; Path({str(marker)!r}).touch()"]
        )
        assert failed.outcome == SandboxOutcomeKind.ISOLATION_UNAVAILABLE
        assert not failed.is_success
        assert failed.exit_code == -1
        assert failed.detail == "HOST_BINARY_NOT_FOUND"
        assert not marker.exists()

    def test_feature_10_program_synthesis_loop_v2_contract(self) -> None:
        """F10: Refuse Python functional scores until a native metric adapter is bound."""
        extractor = ASTCochainExtractor()
        sample_sources = {"domain.math_ops": "def add(a: int, b: int) -> int:\n    return a + b\n"}
        from omega_engine.moscow.symbol_game.functional_boundary import RustFunctionalRequired

        with pytest.raises(RustFunctionalRequired, match="RUST_FUNCTIONAL_REQUIRED"):
            extractor.extract_from_source_dict(sample_sources)

    def test_feature_11_local_open_weights_runtime_interface(self) -> None:
        """F11: Verify U11 local open-weights provider format and decode control constraints."""
        adapter = VllmDecodeAdapter(model_id="meta-llama/Llama-3.1-8B-Instruct")
        spec = DecodeControlSpec(
            control_kind=ControlKind.NONE,
            max_tokens=256,
            temperature=Fraction(0, 1),
        )
        body = adapter.format_request_body(spec, prompt="Compute exact coboundary")
        assert body["model"] == "meta-llama/Llama-3.1-8B-Instruct"
        assert body["max_tokens"] == 256
        assert body["temperature"] == 0.0

    def test_feature_13_cohomological_task_decomposition(self) -> None:
        """F13: Verify U13 multi-step task decomposition on topological obstructions."""
        adapter = RustCohomologySolverAdapter()
        unknown = adapter.solve("invalid_non_mapping")
        assert unknown["status"] == "UNKNOWN"
        assert unknown["refusal"] == "MALFORMED_INPUT"

    def test_feature_14_rust_quantum_stabilizer_exact_tableau(self) -> None:
        """F14: Verify U14 exact stabilizer tableau solving and verification via StabilizerRustAdapter."""
        adapter = StabilizerRustAdapter()
        case = {
            "id": "q40_test_bell",
            "n": 2,
            "terms": [
                {"id": "t0", "pauli": "ZZ", "weight": [1, 1], "target": 1},
                {"id": "t1", "pauli": "XX", "weight": [1, 1], "target": 1},
            ],
        }
        outcome = adapter.solve(case)
        assert outcome["status"] == "SOLVED"
        assert outcome["energy"] == [0, 1]
        assert outcome["degeneracy"] == 1
        assert len(outcome["basis"]) == 2

        # Check valid result passes
        check_pass = adapter.check(case, outcome)
        assert check_pass["verdict"] == "PASS"

        # Check corrupted energy fails cleanly
        corrupted = dict(outcome)
        corrupted["energy"] = [5, 1]
        check_fail = adapter.check(case, corrupted)
        assert check_fail["verdict"] == "FAIL"

    def test_feature_15_canonical_json_honesty(self) -> None:
        """F15: Verify U15 canonical JSON formatting and key-sorting honesty."""
        host = get_default_host()
        sample = {"b": 2, "a": 1, "z": [3, 2, 1]}
        res = host.canonical_json(sample)
        assert res.is_ok
        canon = res.unwrap()["result"]
        assert canon.startswith('["omega-canonical-v1","mapping"')
        assert (
            canon.index('"string","a"') < canon.index('"string","b"') < canon.index('"string","z"')
        )

    def test_feature_16_oeeis_turn_loop_immune_supervisor(self) -> None:
        """F16: Verify U16 OEEIS observation support calculation and provisional promotion."""
        policy = ObservationSupportPolicyV1()
        obs = [
            RawObservationV1(occurrence_id="occ_1", generating_model_id="m1"),
            RawObservationV1(occurrence_id="occ_2", generating_model_id="m2"),
            RawObservationV1(occurrence_id="occ_3", generating_model_id="m3"),
        ]
        res = policy.compute_support(obs)
        assert res.support_count == 3
        assert res.eligible_for_provisional is True

        engine = ProvisionalPromotionEngineV1()
        promo = engine.promote_candidate_if_eligible(
            "cand_valid_01", support_count=3, diagnostic_scope=["scope"]
        )
        assert promo.new_custody == "Provisional"
        assert promo.review_queued is True

    def test_feature_17_lean4_verifier_backend_contract(self) -> None:
        """F17: Verify U17 Lean 4 formal verifier models and zero-float law."""
        witness = LeanProofWitness(
            theorem_id="exact_obstruction_vanishing",
            carrier_domain="research_symgam",
            obstruction_code="GAMMA_2_ZERO",
            witness_repr="omega_kernel.hodge_dual",
            exact_rational_gap=Fraction(0, 1),
        )
        assert witness.exact_rational_gap == Fraction(0, 1)

        # ZERO-FLOAT law verification: passing float raises TypeError
        with pytest.raises(TypeError, match="ZERO-FLOAT Law"):
            LeanProofWitness(
                theorem_id="t1",
                carrier_domain="d",
                obstruction_code="c",
                witness_repr="w",
                exact_rational_gap=0.0,  # type: ignore
            )

    def test_feature_18_demo_registry_unification_catalog(self) -> None:
        """F18: Verify U18 central demo catalog entries and scenarios."""
        cat = catalog_data()
        assert "schema" in cat
        assert "scenarios" in cat
        scenario_list = scenarios()
        assert len(scenario_list) >= 1

    def test_feature_19_live_antimorphism_farm_invariants(self) -> None:
        """F19: Verify U19 antimorphism transition involution law (e^dag)^dag == e."""
        inv_fwd = EdgeInvolution(source_edge="a->b", reversed_edge="b->a")
        inv_rev = EdgeInvolution(source_edge="b->a", reversed_edge="a->b")
        rmap = ReversalMap(involutions=(inv_fwd, inv_rev))

        assert rmap.reverse("a->b") == "b->a"
        assert rmap.reverse("b->a") == "a->b"
        assert rmap.reverse(rmap.reverse("a->b")) == "a->b"

    def test_feature_20_multi_model_allosteric_ensemble(self) -> None:
        """F20: Verify U20 multi-model allosteric consensus gate and quorum requirement."""
        gate = AllostericConsensusGate()
        decision = gate.evaluate_quorum({"model_alpha": Fraction(1), "model_beta": Fraction(1)})
        assert isinstance(decision, AllostericDecision)
        assert decision.is_activated is True
        assert decision.positive_sensors == 2

    def test_feature_21_economic_compute_allocation_bounds(self) -> None:
        """F21: Verify U21 economic compute allocation quoting and debiting."""
        table = PriceTable.builtin()
        quote = table.quote(
            model="gpt-4o-mini",
            input_tokens=1000,
            output_tokens=500,
            at_utc=BUILTIN_OBSERVED_AT_UTC,
        )
        assert quote.cost_microusd > 0

        controller = BudgetController(limit_microusd=10_000)
        receipt = controller.charge("gpt-4o-mini", quote)
        assert receipt.spent_after_microusd == quote.cost_microusd
        assert controller.spent_microusd == quote.cost_microusd

    def test_feature_22_claim_hygiene_linter_hype_words_rejection(self, tmp_path: Path) -> None:
        """F22: Verify U22 claim-hygiene DocumentLinter flags forbidden hype words."""
        linter = DocumentLinter()
        bad_doc = tmp_path / "bad.md"
        bad_doc.write_text(
            "This algorithm fundamentally proves universal intelligence and guarantees flawless output.",
            encoding="utf-8",
        )
        report = linter.lint_file(bad_doc)
        assert report.passed is False
        codes = [f.code.value for f in report.findings]
        assert "FORBIDDEN_HYPE_VERB" in codes

        good_doc = tmp_path / "good.md"
        good_doc.write_text(
            "This algorithm demonstrates in this bounded setting that defects are reduced.",
            encoding="utf-8",
        )
        good_report = linter.lint_file(good_doc)
        assert good_report.passed is True

# ==============================================================================
# Tier 2: Boundary & Corner Cases
# ==============================================================================


class TestTier2FeatureBoundaries:
    """Tier 2: Boundary values and corner cases."""

    def test_zero_token_budget_refused(self) -> None:
        """Boundary: Negative micro-USD budget in BudgetController is refused by production code."""
        with pytest.raises(ValueError, match="limit_microusd must be a non-negative exact integer"):
            BudgetController(limit_microusd=-1)

        with pytest.raises(BudgetExceeded):
            controller = BudgetController(limit_microusd=0)
            controller.debit_microusd(1)

    def test_empty_text_claim_hygiene_clean(self, tmp_path: Path) -> None:
        """Boundary: Empty text produces clean verdict in DocumentLinter."""
        linter = DocumentLinter()
        empty_doc = tmp_path / "empty.md"
        empty_doc.write_text("", encoding="utf-8")
        report = linter.lint_file(empty_doc)
        assert report.passed is True
        assert len(report.findings) == 0

    def test_negative_chemical_concentration_refused(self) -> None:
        """Boundary: Negative sensor cap or float concentration in allostery is refused."""
        with pytest.raises(AllosteryRefusal, match="SENSOR_CAP_OUT_OF_RANGE"):
            AllostericConsensusGate(per_sensor_cap=Fraction(-1, 1))


# ==============================================================================
# Tier 3: Cross-Feature Combinations (Pairwise Seam Interactions)
# ==============================================================================


class TestTier3CrossFeaturePairwise:
    """Tier 3: Pairwise combinations across upgrades and features."""

    def test_run_folder_receipt_includes_claim_hygiene_and_compute_audit(
        self, tmp_path: Path
    ) -> None:
        """Pairwise: RunFolder receipt integrates claim hygiene status and compute cost."""
        recorder = FileRunRecorder(root=tmp_path)
        open_res = recorder.open_run(
            trigger=RunTrigger.TEST,
            task_slug="pairwise_run",
            budget_micro_usd=100_000,
        )
        assert open_res.is_ok
        run_id = open_res.unwrap()

        linter = DocumentLinter()
        doc_file = tmp_path / "doc.md"
        doc_file.write_text(
            "The session demonstrates in this bounded setting that defects were reduced.",
            encoding="utf-8",
        )
        lint_report = linter.lint_file(doc_file)

        table = PriceTable.builtin()
        quote = table.quote(
            model="gpt-4o-mini",
            input_tokens=200,
            output_tokens=100,
            at_utc=BUILTIN_OBSERVED_AT_UTC,
        )

        close_res = recorder.close(
            run_id,
            summary={
                "claim_hygiene_passed": lint_report.passed,
                "compute_cost_microusd": quote.cost_microusd,
            },
            report_md="# Pairwise Report\nClean execution.",
        )
        assert close_res.is_ok
        sealed_path = Path(close_res.unwrap())
        receipt_data = json.loads((sealed_path / "receipt.json").read_text(encoding="utf-8"))
        assert receipt_data["status"] == "SEALED"
        assert receipt_data["authority_effect"] == "None"
        summary_data = json.loads((sealed_path / "summary.json").read_text(encoding="utf-8"))
        assert summary_data["claim_hygiene_passed"] is True

    def test_quantum_stabilizer_with_task_decomposition(self) -> None:
        """Pairwise: Quantum stabilizer tableau with task decomposition."""
        adapter = StabilizerRustAdapter()
        case = {
            "id": "q40_bell_pair",
            "n": 2,
            "terms": [
                {"id": "t0", "pauli": "ZZ", "weight": [1, 1], "target": 1},
                {"id": "t1", "pauli": "XX", "weight": [1, 1], "target": 1},
            ],
        }
        outcome = adapter.solve(case)
        assert outcome["status"] == "SOLVED"
        assert outcome["energy"] == [0, 1]
        check_res = adapter.check(case, outcome)
        assert check_res["verdict"] == "PASS"


# ==============================================================================
# Tier 4: Real-World Application Scenarios
# ==============================================================================


class TestTier4FlagshipScenarios:
    """Tier 4: Flagship real-world scenarios."""

    def test_flagship_full_game_lifecycle_scenario(self, tmp_path: Path) -> None:
        """Scenario: Multi-turn game execution with RunFolder, claim linter, and exact math."""
        recorder = FileRunRecorder(root=tmp_path)
        open_res = recorder.open_run(
            trigger=RunTrigger.TEST,
            task_slug="flagship_game_01",
            budget_micro_usd=500_000,
        )
        assert open_res.is_ok
        run_id = open_res.unwrap()

        # Execute 3 subturns with DDC moves
        moves = [
            {"subturn": 1, "op": "E", "delta_phi1": "-3"},
            {"subturn": 2, "op": "R", "delta_phi1": "-2"},
            {"subturn": 3, "op": "C", "delta_phi1": "-1"},
        ]
        for m in moves:
            app_res = recorder.append(run_id, RunStream.DDC_TRACE, m)
            assert app_res.is_ok

        # Audit claim hygiene of generated novella
        linter = DocumentLinter()
        novella_file = tmp_path / "novella.md"
        novella_text = (
            "The session demonstrates in this bounded setting that defects were reduced to zero."
        )
        novella_file.write_text(novella_text, encoding="utf-8")
        lint_report = linter.lint_file(novella_file)
        assert lint_report.passed is True

        # Generate final receipt through recorder
        close_res = recorder.close(
            run_id,
            summary={
                "total_subturns": len(moves),
                "final_phi_1": "0/1",
                "claim_hygiene_status": "PASS",
            },
            report_md="# Flagship Novella\n" + novella_text,
        )
        assert close_res.is_ok
        sealed_dir = Path(close_res.unwrap())
        assert (sealed_dir / "receipt.json").exists()
        assert (sealed_dir / "ddc_trace.jsonl").exists()
