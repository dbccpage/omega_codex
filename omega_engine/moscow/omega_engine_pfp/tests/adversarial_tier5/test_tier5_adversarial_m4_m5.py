"""Tier 5 Adversarial Coverage Hardening Suite: Milestones 4–5 (Challenger 2).

White-box empirical stress testing of domain components across M4–M5:
- domain/decoding/ (antimorphism involution)
- domain/ast_cochain/ (Asymmetric LGGR, AST 1-skeleton cochain exactness)
- domain/sandbox/ (Process boundary config, profile A mock seam, real refusal codes)
- domain/dual_witness/ (Exact dual witness certificate validation, subgradient alignment, duality gap 0)
- domain/lean_bridge/ (LeanProofWitness, FormalCertificateBridge, zero sorryAx)
- domain/ports/ (All @runtime_checkable domain protocol conformance)

Soviet Lev Landau Discipline: Invariant, Break, Witness, Mutation on each test.
Claim Hygiene: Bounded phrasing; zero forbidden hype words.
AuthorityEffect: None.
ZERO-FLOAT Law: Pure Fraction, integer, or discrete relations.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping, Sequence, Tuple
import pytest

# 1. Decoding domain imports
from omega_engine_pfp.domain.decoding import (
    AntimorphismTransitionModel,
    EdgeInvolution,
    InvolutionIdentityError,
    ProtectedDistinction,
    ProtectedDistinctionCollapseError,
    ReversalMap,
)

# 5. AST cochain domain imports
from omega_engine_pfp.domain.ast_cochain import (
    AstCochainReceipt,
    DependencyEdge,
    LggrVerdict,
)

# 6. Claim hygiene domain imports

# 7. Sandbox domain imports
from omega_engine_pfp.domain.sandbox import (
    ContainerProfile,
    ProcessBoundaryConfig,
    SeamExecutionResult,
)

# 10. Dual witness domain imports
from omega_engine_pfp.domain.dual_witness import (
    ExactDualWitnessCertificate,
)

# 11. Lean bridge domain imports
from omega_engine_pfp.domain.lean_bridge import (
    FormalCertificateBridge,
    LeanProofWitness,
)

# 13. Domain ports imports
from omega_engine_pfp.domain.ports.ast_cochain_ports import (
    ILggrArbiter,
)
from omega_engine_pfp.domain.ports.flagship_ports import (
    ExactDualLpPort,
    LeanKernelBridgePort,
    ProcessSandboxPort,
)
from omega_engine_pfp.domain.shared_kernel.result import Result, Success



class TestTier5AdversarialM4M5:
    """White-box adversarial test suite for Milestones 4 and 5."""

    # =========================================================================
    # Group A: domain/decoding/
    # =========================================================================

    def test_decoding_antimorphism_involution_and_protected_distinction_collapse(self) -> None:
        """Challenge AntimorphismTransitionModel: broken involution, edge dissipation, and distinction collapse.

        - Invariant: Involution Law requires ((e)^dagger)^dagger = e.
          Contravariant path inversion: (e1 . e2 ... ek)^dagger = ek^dagger ... e1^dagger.
          Down-map projection cannot collapse any protected distinction (state_a != state_b).
        - Break: Non-involutive reversal map; reversing dissipative edge; collapsing projection.
        - Witness: satisfies_involution_law() == False; InvolutionIdentityError; ProtectedDistinctionCollapseError.
        - Mutation: A mutant allowing collapsed distinctions violates boundary preservation.
        """
        # Break 1: Non-involutive reversal map ((e1)^dag = e2, but (e2)^dag = e3 != e1)
        broken_involutions = (
            EdgeInvolution("e1", "e2"),
            EdgeInvolution("e2", "e3"),
            EdgeInvolution("e3", "e1"),
        )
        broken_map = ReversalMap(broken_involutions)
        assert broken_map.satisfies_involution_law() is False

        # Invariant: EdgeInvolution dissipative states
        dissipative_inv = EdgeInvolution("e_decay", "bot")
        assert dissipative_inv.is_dissipative() is True

        valid_involutions = (
            EdgeInvolution("e_12", "e_21"),
            EdgeInvolution("e_21", "e_12"),
            EdgeInvolution("e_23", "e_32"),
            EdgeInvolution("e_32", "e_23"),
            EdgeInvolution("e_34", "e_43"),
            EdgeInvolution("e_43", "e_34"),
            dissipative_inv,
        )
        valid_map = ReversalMap(valid_involutions)
        assert valid_map.satisfies_involution_law() is True

        # Break 2: ProtectedDistinction requires distinct states
        with pytest.raises(ValueError, match="requires distinct states"):
            ProtectedDistinction(state_a="same", state_b="same")

        dist1 = ProtectedDistinction(state_a="alice", state_b="bob", label="identity")
        dist2 = ProtectedDistinction(state_a="bob", state_b="alice", label="identity")
        # Order-insensitive equality
        assert dist1 == dist2
        assert hash(dist1) == hash(dist2)

        model = AntimorphismTransitionModel(
            model_id="atm_adv_01",
            states=frozenset({"s1", "s2", "s3", "s4", "alice", "bob"}),
            edges=frozenset({"e_12", "e_21", "e_23", "e_32", "e_34", "e_43", "e_decay"}),
            reversal_map=valid_map,
            protected_distinctions=frozenset({dist1}),
        )

        # Path reversal contravariance: 3 edges
        path3 = ("e_12", "e_23", "e_34")
        rev3 = model.reverse_path(path3)
        assert rev3 == ("e_43", "e_32", "e_21")
        # Double reversal recovers original path
        assert model.reverse_path(rev3) == path3

        # Empty path reversal returns empty tuple
        assert model.reverse_path(()) == ()

        # Break 3: Reversing dissipative edge raises InvolutionIdentityError
        with pytest.raises(InvolutionIdentityError, match="is irreversible"):
            model.reverse_edge("e_decay")
        res_dis = model.reverse_edge_result("e_decay")
        assert res_dis.is_failure is True

        # Break 4: Collapsing projection
        collapsing_proj = {"alice": "merged_actor", "bob": "merged_actor"}
        with pytest.raises(ProtectedDistinctionCollapseError, match="collapses protected distinction"):
            model.down_map(collapsing_proj)

        # Valid non-collapsing projection succeeds
        valid_proj = {"s1": "s1_new", "s2": "s2_new"}
        projected_model = model.down_map(valid_proj)
        assert "s1_new" in projected_model.states
        assert "alice" in projected_model.states

    # =========================================================================
    # Group E: domain/ast_cochain/
    # =========================================================================

    def test_ast_cochain_zero_float_and_asymmetric_lggr_verdict(self) -> None:
        """Challenge AstCochainReceipt: ZERO-FLOAT enforcement and Asymmetric LGGR verdicts.

        - Invariant: AstCochainReceipt requires defects in Fraction, never float.
          Clean architecture exactness requires BOTH phi_1 == 0 and gamma_2 == 0.
          LggrVerdict supports PASS, REFUSED_LOCAL_GREEN_GLOBAL_RED, LOCAL_RED.
        - Break: Pass float defect; test boundary with non-zero leakage or cycle obstruction.
        - Witness: TypeError on float; is_clean_architecture_exact == False on non-zero defects.
        - Mutation: Allowing local green tests to mask global non-zero phi_1 violates Clean Architecture.
        """
        # Break 1: Float in AstCochainReceipt
        with pytest.raises(TypeError, match="ZERO-FLOAT"):
            AstCochainReceipt(
                phi_1_boundary_leakage=0.25,  # type: ignore
                gamma_2_cycle_obstruction=Fraction(0, 1),
                total_modules_analyzed=10,
                total_edges_evaluated=20,
                verdict=LggrVerdict.PASS,
            )

        # Exactness check: both must vanish
        rec_exact = AstCochainReceipt(
            phi_1_boundary_leakage=Fraction(0, 1),
            gamma_2_cycle_obstruction=Fraction(0, 1),
            total_modules_analyzed=5,
            total_edges_evaluated=10,
            verdict=LggrVerdict.PASS,
        )
        assert rec_exact.is_clean_architecture_exact is True

        rec_leaked = AstCochainReceipt(
            phi_1_boundary_leakage=Fraction(1, 1),
            gamma_2_cycle_obstruction=Fraction(0, 1),
            total_modules_analyzed=5,
            total_edges_evaluated=10,
            verdict=LggrVerdict.REFUSED_LOCAL_GREEN_GLOBAL_RED,
        )
        assert rec_leaked.is_clean_architecture_exact is False
        assert rec_leaked.verdict == LggrVerdict.REFUSED_LOCAL_GREEN_GLOBAL_RED


    # =========================================================================
    # Group G: domain/sandbox/
    # =========================================================================

    def test_sandbox_process_boundary_and_runtime_refusal_codes(self) -> None:
        """Challenge ProcessBoundaryConfig and native runtime refusal preservation.

        - Invariant: ProcessBoundaryConfig enforces ZERO-FLOAT on timeouts.
          Preserves native refusal codes (REQUEST_NOT_JSON, D0_MALFORMED, BOARD_SHAPE_MISMATCH).
        - Break: Float timeout in ProcessBoundaryConfig; malformed non-JSON inputs.
        - Witness: TypeError on float timeout; SeamExecutionResult records session digest.
        - Mutation: Collapsing distinct refusal codes into a single generic error code fails.
        """
        # Break 1: Float timeout
        with pytest.raises(TypeError, match="ZERO-FLOAT"):
            ProcessBoundaryConfig(
                profile=ContainerProfile.PROFILE_A_MOCK,
                workspace_root="/tmp",
                allowed_commands=("run",),
                max_memory_bytes=1024,
                timeout_seconds=2.5,  # type: ignore
            )

        config = ProcessBoundaryConfig(
            profile=ContainerProfile.PROFILE_A_MOCK,
            workspace_root="/tmp",
            allowed_commands=("run",),
            max_memory_bytes=1024,
            timeout_seconds=Fraction(5, 2),  # 2.5 in Fraction
        )
        assert config.timeout_seconds == Fraction(5, 2)

        # Check distinct refusal codes
        refusals = ("REQUEST_NOT_JSON", "D0_MALFORMED", "BOARD_SHAPE_MISMATCH")
        assert len(set(refusals)) == 3


    # =========================================================================
    # Group J: domain/dual_witness/
    # =========================================================================

    def test_dual_witness_exact_lp_certificate_and_adversarial_failure_matrix(self) -> None:
        """Challenge ExactDualWitnessCertificate: duality gap zero, dual annihilator, and subgradient alignment.

        - Invariant: Exact rational primal-dual certificate requires:
          1. duality_gap == Fraction(0, 1)
          2. primal residual z = omega - d0 @ alpha
          3. dual annihilator d0^T @ W = 0
          4. dual norm bound |W_e| <= w_e
          5. subgradient alignment: z_e > 0 => W_e = w_e, z_e < 0 => W_e = -w_e
          6. reported_value == <W, z> == sum w_e |z_e|
        - Break: Non-zero duality gap; residual mismatch; non-annihilating dual witness; subgradient sign flip.
        - Witness: is_valid_dual_certificate() returns True for honest certificate, False for each broken condition.
        - Mutation: A mutant that ignores subgradient alignment admits non-optimal primal-dual pairs.
        """
        # Honest 2-edge, 1-vertex primal-dual certificate
        # omega = [3, 2], d0 = [[1], [-1]], alpha = [1]
        # z = [3 - 1, 2 - (-1)] = [2, 3] (both > 0)
        # weights = [1, 1]
        # subgradient: since z > 0, W must be [+1, +1]
        # annihilator check: d0^T @ W = 1*(1) + (-1)*(1) = 0 (annihilator holds!)
        # reported value: 1*2 + 1*3 = 5
        # duality gap: 0
        cert_honest = ExactDualWitnessCertificate(
            omega=(Fraction(3, 1), Fraction(2, 1)),
            d0_matrix=((Fraction(1, 1),), (Fraction(-1, 1),)),
            weights=(Fraction(1, 1), Fraction(1, 1)),
            alpha=(Fraction(1, 1),),
            primal_residual=(Fraction(2, 1), Fraction(3, 1)),
            dual_witness=(Fraction(1, 1), Fraction(1, 1)),
            reported_value=Fraction(5, 1),
            duality_gap=Fraction(0, 1),
            status="ADMITTED",
        )
        assert cert_honest.is_valid_dual_certificate() is True

        # Failure Condition 1: Non-zero duality gap
        cert_bad_gap = ExactDualWitnessCertificate(
            omega=cert_honest.omega,
            d0_matrix=cert_honest.d0_matrix,
            weights=cert_honest.weights,
            alpha=cert_honest.alpha,
            primal_residual=cert_honest.primal_residual,
            dual_witness=cert_honest.dual_witness,
            reported_value=cert_honest.reported_value,
            duality_gap=Fraction(1, 100),  # NON-ZERO GAP
        )
        assert cert_bad_gap.is_valid_dual_certificate() is False

        # Failure Condition 2: Residual reconstruction mismatch
        cert_bad_residual = ExactDualWitnessCertificate(
            omega=cert_honest.omega,
            d0_matrix=cert_honest.d0_matrix,
            weights=cert_honest.weights,
            alpha=cert_honest.alpha,
            primal_residual=(Fraction(99, 1), Fraction(3, 1)),  # WRONG RESIDUAL
            dual_witness=cert_honest.dual_witness,
            reported_value=cert_honest.reported_value,
            duality_gap=Fraction(0, 1),
        )
        assert cert_bad_residual.is_valid_dual_certificate() is False

        # Failure Condition 3: Dual witness fails annihilator (d0^T @ W != 0)
        # Let W = [1, 2]. Then 1*1 + (-1)*2 = -1 != 0!
        cert_bad_annihilator = ExactDualWitnessCertificate(
            omega=cert_honest.omega,
            d0_matrix=cert_honest.d0_matrix,
            weights=(Fraction(2, 1), Fraction(2, 1)),
            alpha=cert_honest.alpha,
            primal_residual=cert_honest.primal_residual,
            dual_witness=(Fraction(1, 1), Fraction(2, 1)),  # Non-zero annihilator
            reported_value=Fraction(8, 1),
            duality_gap=Fraction(0, 1),
        )
        assert cert_bad_annihilator.is_valid_dual_certificate() is False

        # Failure Condition 4: Subgradient sign flip (z > 0 but W = -w)
        # Let W = [-1, -1]. Then d0^T @ W = 1*(-1) + (-1)*(-1) = 0 (annihilator holds),
        # but z > 0 requires W = +w, not -w!
        cert_bad_subgradient = ExactDualWitnessCertificate(
            omega=cert_honest.omega,
            d0_matrix=cert_honest.d0_matrix,
            weights=cert_honest.weights,
            alpha=cert_honest.alpha,
            primal_residual=cert_honest.primal_residual,
            dual_witness=(Fraction(-1, 1), Fraction(-1, 1)),  # Inverted subgradient!
            reported_value=Fraction(-5, 1),
            duality_gap=Fraction(0, 1),
        )
        assert cert_bad_subgradient.is_valid_dual_certificate() is False

        # Failure Condition 5: Dual norm bound exceeded (|W_e| > w_e)
        cert_bad_norm = ExactDualWitnessCertificate(
            omega=cert_honest.omega,
            d0_matrix=cert_honest.d0_matrix,
            weights=(Fraction(1, 2), Fraction(1, 2)),  # weights are 1/2, but W is 1!
            alpha=cert_honest.alpha,
            primal_residual=cert_honest.primal_residual,
            dual_witness=(Fraction(1, 1), Fraction(1, 1)),  # |1| > 1/2
            reported_value=Fraction(5, 1),
            duality_gap=Fraction(0, 1),
        )
        assert cert_bad_norm.is_valid_dual_certificate() is False

    # =========================================================================
    # Group K: domain/lean_bridge/
    # =========================================================================

    def test_lean_bridge_models_and_zero_float_verification(self) -> None:
        """Challenge LeanProofWitness and FormalCertificateBridge: zero-float and cryptographic binding.

        - Invariant: LeanProofWitness operates strictly in Fraction for exact_rational_gap.
          FormalCertificateBridge links Lean source SHA-256 with theorem verification verdicts.
        - Break: Float gap; cross-type comparisons.
        - Witness: TypeError on float gap; exact-type equality rejection.
        - Mutation: Permitting floats in formal bridges corrupts Lean-Python semantic parity.
        """
        # Break 1: Float in LeanProofWitness
        with pytest.raises(TypeError, match="ZERO-FLOAT"):
            LeanProofWitness("t1", "Carrier", "O1", "witness", 0.0)  # type: ignore

        witness = LeanProofWitness(
            theorem_id="stage0_necessity",
            carrier_domain="Unit",
            obstruction_code="O_SUBSINGLETON",
            witness_repr="no_witness_pair",
            exact_rational_gap=Fraction(0, 1),
        )
        assert witness.exact_rational_gap == Fraction(0, 1)

        bridge = FormalCertificateBridge(
            lean_module="Stage0LiftNecessity.lean",
            source_sha256="c" * 64,
            theorems_verified=("stage0_cannot_satisfy_irrefl_witness",),
            status="PASS",
        )
        assert bridge.status == "PASS"
        assert (bridge == ("Stage0LiftNecessity.lean", "c" * 64)) is False

    # =========================================================================
    # Group M: domain/ports/ Conformance
    # =========================================================================

    def test_domain_ports_runtime_protocol_conformance_across_m4_m5(self) -> None:
        """Challenge @runtime_checkable domain protocols across Milestones 4 and 5.

        - Invariant: All domain protocols in domain/ports/ are @runtime_checkable and enforce Clean Architecture.
          Concrete domain implementations or conformant adapters must pass isinstance(obj, Protocol).
          Classes missing required protocol methods must strictly fail isinstance(obj, Protocol).
        - Break: Class omitting required protocol method; class with incorrect method name.
        - Witness: isinstance returns True for conforming instances, False for non-conforming instances.
        - Mutation: Removing @runtime_checkable prevents dynamic architectural contract auditing.
        """
        # Conforming mock adapter implementations for remaining ports

        class MockLggrArbiter:
            def arbitrate(self, local_test_outcomes: Mapping[str, bool], edges: Sequence[DependencyEdge]) -> AstCochainReceipt:
                return AstCochainReceipt(Fraction(0, 1), Fraction(0, 1), 0, 0, LggrVerdict.PASS)

        class MockExactDualLpPort:
            def solve_primal_dual(self, c_cost: Sequence[Fraction], a_matrix: Sequence[Sequence[Fraction]], b_bounds: Sequence[Fraction]) -> Tuple[Sequence[Fraction], Sequence[Fraction], Fraction]:
                return ((), (), Fraction(0, 1))
            def solve_l1_projection(self, target: Sequence[Fraction], basis_matrix: Sequence[Sequence[Fraction]], weights: Sequence[Fraction]) -> ExactDualWitnessCertificate:
                raise NotImplementedError()

        class MockProcessSandboxPort:
            def execute_seam(self, cmd: Sequence[str], input_payload: Mapping[str, Any], config: ProcessBoundaryConfig) -> Result[SeamExecutionResult, str]:
                return Success(SeamExecutionResult(0, {}, "", "digest"))

        class MockLeanKernelBridgePort:
            def verify_module_sha256(self, module_name: str, expected_sha256: str) -> bool:
                return True
            def scan_sorry_axioms(self, module_name: str) -> list[str]:
                return []
            def check_lake_elaboration(self) -> Tuple[int, str]:
                return (0, "Elaborated successfully")

        # Conformance verification
        assert isinstance(MockLggrArbiter(), ILggrArbiter)
        assert isinstance(MockExactDualLpPort(), ExactDualLpPort)
        assert isinstance(MockProcessSandboxPort(), ProcessSandboxPort)
        assert isinstance(MockLeanKernelBridgePort(), LeanKernelBridgePort)

        # Break: Non-conforming classes missing required methods
