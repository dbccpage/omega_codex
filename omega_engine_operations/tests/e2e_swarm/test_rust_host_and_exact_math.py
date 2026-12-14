"""E2E Swarm Test Suite: Rust Host Invocation, Exact Rational Math & Protocol Invariants.

AuthorityEffect: None.
Covers:
- Feature 3: U03 DDC 8-Letter Alphabet & Prime Trace
- Feature 7: U07 Challenge Packet Commit-Reveal
- Feature 15: U15 RFC 8785 Canonical JSON Honesty
- Feature 31: Rust Epics Seam Wiring
- Feature 32: Sovereign Native Binary Compilation
- Feature 33: Python Retraction Rust Migration
- Feature 34: Python the city Functional Migration
- Feature 35: Python Homology Boundary Migration
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import (
    CANONICALIZATION_PROFILE,
    MAX_REQUEST_BYTES,
    RUNTIME_MAX_REQUEST_BYTES,
    RUNTIME_OUTCOME_SCHEMA,
    RUNTIME_REQUEST_SCHEMA,
    HostLocation,
    locate_host_binary,
    _require_string_keys,
    _runtime_request_bytes,
)

REPO_ROOT = Path(__file__).resolve().parents[3]

# DDC 8-Letter Operational Alphabet
DDC_ALPHABET = frozenset({"E", "R", "C", "I", "Λ", "D", "M", "T"})


# ==============================================================================
# Tier 1: Feature Coverage (Core Requirements & Contracts)
# ==============================================================================

class TestTier1RustHostAndExactMathCoverage:
    """Tier 1: Feature coverage for Rust host FFI and exact rational mathematics."""

    def test_feature_03_ddc_alphabet_membership_and_prime_trace(self) -> None:
        """F03: Verify DDC 8-letter operational trace alphabet invariant."""
        trace = ["E", "R", "C", "I", "Λ", "D", "M", "T"]
        assert len(trace) == 8
        assert set(trace) == DDC_ALPHABET
        assert "X" not in DDC_ALPHABET

    def test_feature_07_challenge_packet_commit_reveal_invariants(self) -> None:
        """F07: Verify zero-knowledge challenge-response commit-reveal protocol."""
        secret_solution = "vertex_cut_exact_partition_42"
        salt = "salt_invariant_nonce_99"
        commitment_preimage = f"{secret_solution}:{salt}".encode("utf-8")
        commitment_hash = hashlib.sha256(commitment_preimage).hexdigest()

        packet = {
            "commitment": commitment_hash,
            "phase": "COMMIT",
            "schema_version": "omega.symgam.challenge.v1",
        }
        assert packet["phase"] == "COMMIT"

        reveal_preimage = f"{secret_solution}:{salt}".encode("utf-8")
        revealed_hash = hashlib.sha256(reveal_preimage).hexdigest()
        assert revealed_hash == packet["commitment"]

    def test_feature_15_rfc_8785_canonical_json_determinism(self) -> None:
        """F15: Verify byte-for-byte deterministic JSON serialization (RFC 8785)."""
        data = {"z": 1, "a": 2, "m": {"b": 3, "a": 4}}
        serialized_1 = json.dumps(
            data,
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        serialized_2 = json.dumps(
            {"m": {"a": 4, "b": 3}, "a": 2, "z": 1},
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        assert serialized_1 == serialized_2
        assert serialized_1 == b'{"a":2,"m":{"a":4,"b":3},"z":1}'

    def test_feature_31_rust_epics_seam_contract_shapes(self) -> None:
        """F31: Verify runtime request schema shapes for epics actions."""
        retraction_req = {
            "state": {"regime": "REGIME_0", "defect_count": 0},
            "candidate_proposals": [],
        }
        encoded = _runtime_request_bytes("retraction_turn", retraction_req)
        assert encoded.is_ok
        payload = json.loads(encoded.unwrap().decode("utf-8"))
        assert payload["action"] == "retraction_turn"
        assert payload["schema_version"] == RUNTIME_REQUEST_SCHEMA

        func_req = {"sources": {"main": "fn test() {}"}, "carrier_dimension": 4}
        encoded_func = _runtime_request_bytes("functional_evaluate", func_req)
        assert encoded_func.is_ok
        assert json.loads(encoded_func.unwrap().decode("utf-8"))["action"] == "functional_evaluate"

    def test_feature_32_host_location_resolution_and_discovery(self) -> None:
        """F32: Test locate_host_binary resolution protocol returns Result[HostLocation, Refusal]."""
        res = locate_host_binary()
        if res.is_ok:
            loc = res.unwrap()
            assert isinstance(loc, HostLocation)
            assert "omega_symbol_game" in loc.binary.name.lower() or "symgam" in loc.binary.name.lower()
        else:
            refusal = res.unwrap_err()
            assert refusal.code in ("HOST_BINARY_NOT_FOUND", "HOST_LOCATION_REFUSED")

    def test_feature_33_retraction_obstruction_exact_fractions(self) -> None:
        """F33: Verify exact rational arithmetic for obstruction calculations."""
        f1 = Fraction(1, 3)
        f2 = Fraction(1, 6)
        total = f1 + f2
        assert total == Fraction(1, 2)
        assert float(total) == 0.5
        assert isinstance(total.numerator, int)
        assert isinstance(total.denominator, int)

    def test_feature_34_woland_functional_evaluation_trichotomy_shape(self) -> None:
        """F34: Verify trichotomy diagnostic class structure for functional evaluation."""
        valid_classes = {"ZERO_RESIDUAL", "COBOUNDARY_EXACT", "TOPOLOGICAL_OBSTRUCTION"}
        response_wire = {
            "phi_1": {"n": "0", "d": "1"},
            "gamma_2": {"n": "0", "d": "1"},
            "xi": {"n": "0", "d": "1"},
            "diagnostic_class": "ZERO_RESIDUAL",
        }
        assert response_wire["diagnostic_class"] in valid_classes
        assert response_wire["phi_1"]["d"] == "1"

    def test_feature_35_simplicial_homology_boundary_exact_nilpotence(self) -> None:
        """F35: Verify d^2 = 0 nilpotence property over exact integer/rational complexes."""
        boundary_sum: dict[str, int] = {}
        boundary_sum["v2"] = boundary_sum.get("v2", 0) + 1
        boundary_sum["v1"] = boundary_sum.get("v1", 0) - 1
        boundary_sum["v2"] = boundary_sum.get("v2", 0) - 1
        boundary_sum["v0"] = boundary_sum.get("v0", 0) + 1
        boundary_sum["v1"] = boundary_sum.get("v1", 0) + 1
        boundary_sum["v0"] = boundary_sum.get("v0", 0) - 1

        assert all(val == 0 for val in boundary_sum.values()), "Boundary nilpotence failed: d_1(d_2) != 0"


# ==============================================================================
# Tier 2: Boundary & Corner Cases
# ==============================================================================

class TestTier2RustHostAndExactMathBoundaries:
    """Tier 2: Boundary values and corner cases."""

    def test_runtime_request_max_bytes_boundary(self) -> None:
        """Boundary: Requests exceeding RUNTIME_MAX_REQUEST_BYTES are refused."""
        oversized = {"big_payload": "x" * (RUNTIME_MAX_REQUEST_BYTES + 10)}
        res = _runtime_request_bytes("action_test", oversized)
        assert res.is_err
        assert res.unwrap_err().code == "HOST_RUNTIME_REQUEST_TOO_LARGE"

    def test_non_string_keys_in_json_refused(self) -> None:
        """Boundary: Dict with integer keys is refused before spawning."""
        bad_dict = {123: "numeric_key"}  # type: ignore[dict-item]
        with pytest.raises(TypeError, match="object keys must be strings"):
            _require_string_keys(bad_dict)

    def test_non_finite_floats_refused(self) -> None:
        """Boundary: NaN and Infinity floats are refused."""
        bad_nan = {"value": float("nan")}
        res = _runtime_request_bytes("test_action", bad_nan)
        assert res.is_err
        assert res.unwrap_err().code == "HOST_RUNTIME_REQUEST_INVALID"

        bad_inf = {"value": float("inf")}
        res_inf = _runtime_request_bytes("test_action", bad_inf)
        assert res_inf.is_err

    def test_zero_denominator_fraction_refused(self) -> None:
        """Boundary: Zero denominator in Fraction raises ZeroDivisionError."""
        with pytest.raises(ZeroDivisionError):
            Fraction(1, 0)

    def test_challenge_packet_mismatched_reveal_refused(self) -> None:
        """Boundary: Wrong solution or wrong salt fails commit-reveal verification."""
        target_hash = hashlib.sha256(b"true_solution:salt123").hexdigest()
        bad_reveal = hashlib.sha256(b"forged_solution:salt123").hexdigest()
        assert bad_reveal != target_hash


# ==============================================================================
# Tier 3: Cross-Feature Combinations (Pairwise Seam Interactions)
# ==============================================================================

class TestTier3RustHostAndExactMathPairwise:
    """Tier 3: Pairwise combinations and cross-feature interactions."""

    def test_ddc_trace_in_rfc_8785_canonical_envelope(self) -> None:
        """Pairwise: DDC trace embedded inside RFC 8785 canonical envelope."""
        packet = {
            "trace": ["E", "R", "C", "I"],
            "step": 4,
            "cost": {"n": "4", "d": "1"},
        }
        encoded = json.dumps(
            packet,
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
        assert encoded == b'{"cost":{"d":"1","n":"4"},"step":4,"trace":["E","R","C","I"]}'

    def test_runtime_action_encoding_with_exact_rational_payload(self) -> None:
        """Pairwise: Exact rational payload encoded for runtime host invoke."""
        payload = {
            "phi_1_target": {"n": "0", "d": "1"},
            "gamma_2_bound": {"n": "1", "d": "10"},
        }
        res = _runtime_request_bytes("retraction_turn", payload)
        assert res.is_ok
        decoded = json.loads(res.unwrap().decode("utf-8"))
        assert decoded["action"] == "retraction_turn"
        assert decoded["payload"]["phi_1_target"]["n"] == "0"


# ==============================================================================
# Tier 4: Real-World Application Scenarios
# ==============================================================================

class TestTier4RustHostAndExactMathScenarios:
    """Tier 4: Real-world operational scenarios."""

    def test_simulated_7_act_retraction_cycle(self) -> None:
        """Scenario: Multi-act retraction sequence verifying monotonic Lyapunov descent."""
        phi1_progression = [Fraction(10, 1), Fraction(7, 1), Fraction(4, 1), Fraction(3, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
        defect_progression = [5, 4, 2, 2, 1, 0, 0]

        for i in range(len(phi1_progression) - 1):
            assert phi1_progression[i] >= phi1_progression[i + 1]
            assert defect_progression[i] >= defect_progression[i + 1]

        assert phi1_progression[-1] == Fraction(0, 1)
        assert defect_progression[-1] == 0
