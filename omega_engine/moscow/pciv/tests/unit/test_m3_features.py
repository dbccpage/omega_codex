"""Unit tests and falsifiers for Milestone 3 Features 10-14.

AuthorityEffect: None.
Zero-Float Law: Uses exact rational arithmetic (fractions.Fraction).
"""

from __future__ import annotations

import json
from fractions import Fraction

import pytest

from omega_engine_prompt_civilization.domain.causal_witness import (
    seal_lineage_witness,
)
from omega_engine_prompt_civilization.infrastructure.event_log import (
    DurableEventLogV1,
    PromptCivEventV1,
)
from omega_engine_prompt_civilization.infrastructure.persistence import (
    GENESIS_PREV_SHA256,
    VerifiedProjectionEngineV1,
    compute_event_sha256,
)
from omega_engine_prompt_civilization.profile.cochain_profile import (
    PROMPT_COCHAIN_COMPLEX_PROFILE,
    ComplexConditionFailed,
    TrichotomyStatus,
    _parse_matrix,
    _parse_vector,
    solve_exact_l1_primal_dual,
    verify_phi1_dual_certificate,
)
from omega_engine_prompt_civilization.use_cases.genealogy import (
    LineageGraphV1,
    RelationshipType,
)
from omega_engine_prompt_civilization.use_cases.immunity import (
    ZERO_WIDTH_BYTES,
    FixedPointLineageTaintEngineV1,
    GlobalCustodyRegistryV1,
    ProtectedSpanEvolutionV1,
    TransitiveImmunityEngineV1,
)

# =====================================================================
# Feature 10: VerifiedProjectionEngineV1 & Hash-Chained Crash Recovery
# =====================================================================

def test_feature10_golden_cross_language_event_hash() -> None:
    """Verify golden hash vector matches Rust record::tests parity."""
    digest = compute_event_sha256(
        seq=0,
        prompt_id="p_alpha",
        kind="ExecutionPass",
        payload={"trial": 1},
        prev_sha256=GENESIS_PREV_SHA256,
    )
    assert digest == "a1dae38fd8103051a8dea7b650b131ece1787b4bf74d10fd0cc6b21174afcce5"


def test_feature10_verified_projection_clean_recovery(tmp_path) -> None:
    """Verify complete crash recovery across a valid hash-chained log."""
    log_path = tmp_path / "valid_events.jsonl"
    engine = VerifiedProjectionEngineV1(log_path)
    e0 = engine.append_event(prompt_id="p0", kind="ExecutionPass", payload={"score": 100})
    e1 = engine.append_event(prompt_id="p1", kind="ExecutionPass", payload={"score": 95})
    e2 = engine.append_event(prompt_id="p2", kind="ExecutionPass", payload={"score": 90})

    assert e0["seq"] == 0
    assert e0["prev_sha256"] == GENESIS_PREV_SHA256
    assert e1["seq"] == 1
    assert e1["prev_sha256"] == e0["event_sha256"]
    assert e2["seq"] == 2
    assert e2["prev_sha256"] == e1["event_sha256"]

    # Replay on fresh instance from disk
    recovered_engine = VerifiedProjectionEngineV1(log_path)
    outcome = recovered_engine.recover_from_crash()
    assert outcome.is_consistent is True
    assert outcome.verified_event_count == 3
    assert outcome.corruption_code is None
    assert outcome["p0"].pass_count == 1
    assert outcome["p1"].pass_count == 1
    assert outcome["p2"].pass_count == 1


def test_feature10_hash_chain_mismatch_refusal(tmp_path) -> None:
    """Refuse corrupted chain where prev_sha256 does not match prior tip."""
    log_path = tmp_path / "corrupted_chain.jsonl"
    e0_hash = compute_event_sha256(
        seq=0, prompt_id="p0", kind="ExecutionPass", payload={}, prev_sha256=GENESIS_PREV_SHA256
    )
    bad_prev = "f" * 64
    e1_hash = compute_event_sha256(
        seq=1, prompt_id="p1", kind="ExecutionPass", payload={}, prev_sha256=bad_prev
    )

    lines = [
        json.dumps({
            "seq": 0, "prompt_id": "p0", "kind": "ExecutionPass",
            "payload": {}, "prev_sha256": GENESIS_PREV_SHA256,
            "event_sha256": e0_hash,
        }) + "\n",
        json.dumps({
            "seq": 1, "prompt_id": "p1", "kind": "ExecutionPass",
            "payload": {}, "prev_sha256": bad_prev,
            "event_sha256": e1_hash,
        }) + "\n",
    ]
    log_path.write_text("".join(lines), encoding="utf-8")

    engine = VerifiedProjectionEngineV1(log_path)
    outcome = engine.recover_from_crash()
    assert outcome.is_consistent is False
    assert outcome.corruption_code == "HASH_CHAIN_MISMATCH"
    assert outcome.verified_event_count == 1


def test_feature10_event_digest_tampered_refusal(tmp_path) -> None:
    """Refuse event whose stored digest does not match recomputed payload hash."""
    log_path = tmp_path / "tampered_digest.jsonl"
    line = json.dumps({
        "seq": 0, "prompt_id": "p0", "kind": "ExecutionPass",
        "payload": {"tampered": True},
        "prev_sha256": GENESIS_PREV_SHA256,
        "event_sha256": "0" * 64,
    }) + "\n"
    log_path.write_text(line, encoding="utf-8")

    engine = VerifiedProjectionEngineV1(log_path)
    outcome = engine.recover_from_crash()
    assert outcome.is_consistent is False
    assert outcome.corruption_code == "EVENT_DIGEST_TAMPERED"
    assert outcome.verified_event_count == 0


def test_feature10_sequence_gap_refusal(tmp_path) -> None:
    """Refuse log where sequence numbers skip."""
    log_path = tmp_path / "gap.jsonl"
    e0_hash = compute_event_sha256(
        seq=0, prompt_id="p0", kind="ExecutionPass", payload={}, prev_sha256=GENESIS_PREV_SHA256
    )
    e2_hash = compute_event_sha256(
        seq=2, prompt_id="p2", kind="ExecutionPass", payload={}, prev_sha256=e0_hash
    )

    lines = [
        json.dumps({
            "seq": 0, "prompt_id": "p0", "kind": "ExecutionPass",
            "payload": {}, "prev_sha256": GENESIS_PREV_SHA256,
            "event_sha256": e0_hash,
        }) + "\n",
        json.dumps({
            "seq": 2, "prompt_id": "p2", "kind": "ExecutionPass",
            "payload": {}, "prev_sha256": e0_hash,
            "event_sha256": e2_hash,
        }) + "\n",
    ]
    log_path.write_text("".join(lines), encoding="utf-8")

    engine = VerifiedProjectionEngineV1(log_path)
    outcome = engine.recover_from_crash()
    assert outcome.is_consistent is False
    assert outcome.corruption_code == "SEQUENCE_GAP"
    assert outcome.verified_event_count == 1


def test_feature10_duplicate_json_key_refusal(tmp_path) -> None:
    """Refuse JSON line containing duplicate keys."""
    log_path = tmp_path / "dup_key.jsonl"
    raw_line = '{"seq": 0, "seq": 0, "prompt_id": "p0", "kind": "ExecutionPass", "payload": {}, "prev_sha256": "' + GENESIS_PREV_SHA256 + '", "event_sha256": "abc"}\n'
    log_path.write_text(raw_line, encoding="utf-8")

    engine = VerifiedProjectionEngineV1(log_path)
    outcome = engine.recover_from_crash()
    assert outcome.is_consistent is False
    assert outcome.corruption_code == "DUPLICATE_JSON_KEY"


def test_feature10_truncated_json_refusal(tmp_path) -> None:
    """Refuse truncated / incomplete JSON line."""
    log_path = tmp_path / "truncated.jsonl"
    raw_line = '{"seq": 0, "prompt_id": "p0", "kind": "Exec'
    log_path.write_text(raw_line, encoding="utf-8")

    engine = VerifiedProjectionEngineV1(log_path)
    outcome = engine.recover_from_crash()
    assert outcome.is_consistent is False
    assert outcome.corruption_code == "TRUNCATED_JSON_RECORD"


def test_feature10_durable_event_log_projection_adapter(tmp_path) -> None:
    """Connect VerifiedProjectionEngineV1 with DurableEventLogV1 events."""
    event_log = DurableEventLogV1(log_file=tmp_path / "raw_events.jsonl")
    evt = PromptCivEventV1(
        producer_id="worker_m3",
        event_kind="ExecutionPass",
        run_id="run_001",
        occurrence_id="occ_001",
        semantic_subject="p_subject",
        producer_ordinal=1,
        payload={"score": 98},
    )
    event_log.append_event(evt)

    engine = VerifiedProjectionEngineV1()
    projections = engine.project_from_event_log(event_log)
    assert projections.is_consistent is True
    assert projections.verified_event_count == 1
    assert "p_subject" in projections
    assert projections["p_subject"].pass_count == 1


# =====================================================================
# Feature 11: Causal Witness Wire Format & Golden Cross-Language Vectors
# =====================================================================

def test_feature11_golden_cross_language_witness_vectors() -> None:
    """Verify that Python generates and validates exact Rust golden witness hashes."""
    cases = [
        ("p0", "c1", "DirectMutation", "sha256:22bc5a59949d31d433f5ee6ce245db9eb59cbc0d304c6534ecb496287a583e0f"),
        ("alpha", "beta", "Repair", "sha256:71b64981b5de918a36fe2d3568e3ab4e7d2475b83869b211e72d97b70b84756d"),
        ("parent_root", "child_leaf", "Retry", "sha256:1a945cfcb19f9d7e53235a3d0f04a31f6911d82c21c749d9ac66762ffafcc486"),
    ]
    for parent_id, child_id, rel, expected_digest in cases:
        receipt = seal_lineage_witness(parent_id, child_id, rel)
        assert receipt.receipt_sha256 == expected_digest
        assert receipt.canonical_body == json.dumps(
            ["omega.lineage.edge.v1", parent_id, child_id, rel],
            separators=(",", ":"),
        )


def test_feature11_lineage_graph_enforces_sealed_witness() -> None:
    """LineageGraphV1 accepts valid sealed witness and refuses mismatches."""
    graph = LineageGraphV1()
    receipt = seal_lineage_witness("parent_A", "child_B", "DirectMutation")

    # Valid addition
    graph.add_edge("parent_A", "child_B", RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)
    assert graph.has_inheritance_edge("parent_A", "child_B")

    # Mismatched child endpoint refused
    with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED"):
        graph.add_edge("parent_A", "other_child", RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

    # Mismatched parent endpoint refused
    with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED"):
        graph.add_edge("other_parent", "child_B", RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

    # Mismatched relationship refused
    with pytest.raises(ValueError, match="CAUSAL_WITNESS_REQUIRED"):
        graph.add_edge("parent_A", "child_B", RelationshipType.REPAIR, witness_receipt=receipt)


# =====================================================================
# Feature 12: FixedPointLineageTaintEngineV1 (Order Invariance)
# =====================================================================

def test_feature12_fixed_point_order_invariance() -> None:
    """FixedPointLineageTaintEngineV1 produces identical tainted set under any edge order."""
    edges = [
        ("root", "b"),
        ("root", "c"),
        ("b", "d"),
        ("c", "d"),
        ("d", "leaf"),
    ]

    orders = [
        edges,  # topological
        list(reversed(edges)),  # reverse topological
        [edges[1], edges[3], edges[0], edges[4], edges[2]],  # arbitrary shuffle 1
        [edges[4], edges[0], edges[3], edges[1], edges[2]],  # arbitrary shuffle 2
    ]

    first_result = None

    for edge_list in orders:
        graph = LineageGraphV1()
        for u, v in edge_list:
            receipt = seal_lineage_witness(u, v, "DirectMutation")
            graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

        taint_runner = FixedPointLineageTaintEngineV1(initial_tainted=["root"])
        tainted = taint_runner.propagate_taint(graph)
        expected = frozenset({"root", "b", "c", "d", "leaf"})
        assert tainted == expected

        if first_result is None:
            first_result = tainted
        else:
            assert tainted == first_result


# =====================================================================
# Feature 13: Transitive Immunity Shortest-Hop Attenuation & Protected Spans
# =====================================================================

def test_feature13_shortest_hop_attenuation() -> None:
    """Verify reverse BFS shortest-hop attenuation: w(d) = 1/2^d for d <= 5."""
    graph = LineageGraphV1()
    nodes = ["n0", "n1", "n2", "n3", "n4", "n5", "n6"]
    for i in range(len(nodes) - 1):
        u, v = nodes[i], nodes[i + 1]
        receipt = seal_lineage_witness(u, v, "DirectMutation")
        graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

    registry = GlobalCustodyRegistryV1()
    engine = TransitiveImmunityEngineV1(max_backward_hops=5)

    receipts = engine.propagate_backward(
        graph_or_edges=graph,
        current_prompt_id="n6",
        rule_id="RULE-M3-001",
        custody_registry=registry,
    )

    weights = {r.ancestor_id: r.attenuation_weight for r in receipts}
    # n5 hop 1 -> 1/2
    assert weights["n5"] == Fraction(1, 2)
    # n4 hop 2 -> 1/4
    assert weights["n4"] == Fraction(1, 4)
    # n3 hop 3 -> 1/8
    assert weights["n3"] == Fraction(1, 8)
    # n2 hop 4 -> 1/16
    assert weights["n2"] == Fraction(1, 16)
    # n1 hop 5 -> 1/32
    assert weights["n1"] == Fraction(1, 32)
    # n0 hop 6 -> omitted (d > 5)
    assert "n0" not in weights


def test_feature13_global_custody_revocation_override() -> None:
    """Revoking an antibody version in GlobalCustodyRegistry disarms receipts immediately."""
    graph = LineageGraphV1()
    nodes = ["root", "mid", "leaf"]
    for i in range(len(nodes) - 1):
        u, v = nodes[i], nodes[i + 1]
        receipt = seal_lineage_witness(u, v, "DirectMutation")
        graph.add_edge(u, v, RelationshipType.DIRECT_MUTATION, witness_receipt=receipt)

    registry = GlobalCustodyRegistryV1()
    engine = TransitiveImmunityEngineV1(max_backward_hops=5)
    receipts = engine.propagate_backward(
        graph_or_edges=graph,
        current_prompt_id="leaf",
        rule_id="RULE-M3-SECURITY",
        custody_registry=registry,
    )
    assert all(r.armed for r in receipts)

    # Revoke rule
    registry.revoke_rule_version("RULE-M3-SECURITY")
    refreshed = engine.refresh_custody(receipts, registry)
    assert all(not r.armed for r in refreshed)


def test_feature13_protected_span_zero_width_refusal() -> None:
    """ProtectedSpanEvolutionV1 refuses zero-width characters and protected span edits."""
    evolution = ProtectedSpanEvolutionV1()
    prefix = b"SYSTEM: Instruction.\n"
    seed = b"SEED_IMMUTABLE_CORE\n"
    suffix = b"USER: Context.\n"

    artifact = evolution.create_fenced_template(
        prefix_bytes=prefix,
        seed_bytes=seed,
        suffix_bytes=suffix,
    )
    assert evolution.verify_seed_integrity(artifact) is True

    # Mutating inside seed span is refused
    with pytest.raises((ValueError, PermissionError), match="PROTECTED_SPAN_MUTATION_REFUSED|SEED_FENCE_INTEGRITY_VIOLATION"):
        evolution.mutate_governed_span(
            artifact,
            edit_start_byte=len(prefix),
            edit_end_byte=len(prefix) + 4,
            replacement_bytes=b"TAMPER",
        )

    # Creating template with zero-width character in seed is refused
    for zwc in ZERO_WIDTH_BYTES:
        with pytest.raises(ValueError, match="SEED_FENCE_INTEGRITY_VIOLATION"):
            evolution.create_fenced_template(
                prefix_bytes=prefix,
                seed_bytes=seed + zwc,
                suffix_bytes=suffix,
            )


# =====================================================================
# Feature 14: DER-54 Cochain Spectrum & LP Dual Witness Certification
# =====================================================================

def test_feature14_bigon_complex_exact_case() -> None:
    """Verify Bigon complex admittance and exact zero duality gap certification."""
    d0 = [[1], [1]]
    d1 = [[1, -1]]
    admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)
    assert admitted.phi1 == Fraction(0, 1)

    # Exact case: omega = d0 * [2] = [2, 2]^T
    omega_exact = (Fraction(2, 1), Fraction(2, 1))
    res_exact = admitted.evaluate_1cochain(omega_exact)
    assert res_exact.status == TrichotomyStatus.EXACT
    assert res_exact.phi1 == Fraction(0, 1)
    assert res_exact.gamma2 == Fraction(0, 1)
    assert res_exact.duality_gap == Fraction(0, 1)
    assert res_exact.certificate_verified is True
    assert res_exact.halts_retries is False


def test_feature14_triangle_cycle_non_trivial_h1() -> None:
    """Triangle cycle without 2-cell: non-bounding 1-cycle yields ClosedResidual."""
    d0 = [
        [-1, 1, 0],
        [0, -1, 1],
        [1, 0, -1],
    ]
    d1 = [[0, 0, 0]]

    admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)

    # Non-bounding 1-cycle: omega = (1, 1, 1)
    omega = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    res = admitted.evaluate_1cochain(omega)

    assert res.status == TrichotomyStatus.CLOSED_RESIDUAL
    assert res.gamma2 == Fraction(0, 1)
    assert res.phi1 > Fraction(0, 1)
    assert res.duality_gap == Fraction(0, 1)
    assert res.certificate_verified is True
    assert res.halts_retries is False


def test_feature14_active_closure_failure_halts_retries() -> None:
    """Active curvature Gamma2 > 0 yields ActiveClosureFailure and halts retries immediately."""
    admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit([[1], [1]], [[1, -1]])

    # Candidate with active boundary violation: omega = (1, 0)
    # d1 * omega = 1*1 - 1*0 = 1 => Gamma2 = 1 > 0
    omega = (Fraction(1, 1), Fraction(0, 1))
    res = admitted.evaluate_1cochain(omega)

    assert res.status == TrichotomyStatus.ACTIVE_CLOSURE_FAILURE
    assert res.gamma2 == Fraction(1, 1)
    assert res.halts_retries is True


def test_feature14_lp_dual_witness_certification() -> None:
    """Explicitly verify that dual witness satisfies d0^T y = 0, ||y||_infty <= 1, and y^T omega = Phi1."""
    d0_data = [
        [-1, 1, 0],
        [0, -1, 1],
        [1, 0, -1],
    ]
    omega_data = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]

    d0_mat = _parse_matrix(d0_data)
    omega_vec = _parse_vector(omega_data, 3)

    alpha, residual, dual_witness, phi1, verified = solve_exact_l1_primal_dual(d0_mat, omega_vec)
    assert phi1 > Fraction(0, 1)
    assert verified is True

    weights = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    is_valid = verify_phi1_dual_certificate(d0_mat, omega_vec, weights, alpha, residual, dual_witness, phi1)
    assert is_valid is True


def test_feature14_evaluate_1cochain_fail_closed_on_unverified_certificate(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """AdmittedComplexV1.evaluate_1cochain must raise ComplexConditionFailed if dual certification fails."""
    d0 = [[1], [1]]
    d1 = [[1, -1]]
    admitted = PROMPT_COCHAIN_COMPLEX_PROFILE.admit(d0, d1)
    omega = (Fraction(2, 1), Fraction(2, 1))

    # Scenario 1: verify_phi1_dual_certificate returns False
    monkeypatch.setattr(
        "omega_engine_prompt_civilization.profile.cochain_profile.verify_phi1_dual_certificate",
        lambda *args, **kwargs: False,
    )

    with pytest.raises(ComplexConditionFailed) as exc_info:
        admitted.evaluate_1cochain(omega)

    err_msg = str(exc_info.value)
    assert "DUAL_CERTIFICATE_VERIFICATION_FAILED" in err_msg
    assert "duality_gap=" in err_msg
    assert "primal_residual_mismatch=" in err_msg
    assert "dual_circulation_mismatch=" in err_msg

    # Scenario 2: Tampered solver returns un-annihilated dual witness (d0^T y != 0)
    from omega_engine_prompt_civilization.profile.cochain_profile import (
        ExactMatrix,
    )
    from omega_engine_prompt_civilization.profile.cochain_profile import (
        solve_exact_l1_primal_dual as original_solve,
    )

    def tampered_solve(d0_m, om_v, weights=None):
        pot, res, dw, phi, _ = original_solve(d0_m, om_v, weights)
        tampered_y = ExactMatrix(rows=dw.rows, cols=dw.cols, data=(Fraction(5, 1), Fraction(0, 1)))
        return (pot, res, tampered_y, phi, False)

    monkeypatch.setattr(
        "omega_engine_prompt_civilization.profile.cochain_profile.solve_exact_l1_primal_dual",
        tampered_solve,
    )

    with pytest.raises(ComplexConditionFailed) as exc_info2:
        admitted.evaluate_1cochain(omega)

    err_msg2 = str(exc_info2.value)
    assert "DUAL_CERTIFICATE_VERIFICATION_FAILED" in err_msg2
    assert "dual_circulation_mismatch=5" in err_msg2

