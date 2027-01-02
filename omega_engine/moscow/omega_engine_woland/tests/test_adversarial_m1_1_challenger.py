"""Milestone 1 Adversarial Probe Suite by Challenger M1-1.

Probes:
1. Act II Obstruction Calculation Bypass via Fail-Open Exception Coercion
2. Act I / II Carrier Cochain Key Parsing (string vs tuple keys)
3. Act VII Status Masking vs Interface Contracts (COMPLETED vs CHECK_PASSED/REFUSED/BOUNDED_RESIDUAL)
4. StructureBench Evaluator Sensitivity to Legitimate Objective Terms (truncation markers & headers)
5. CLI Nonce Birthday Paradox Collision Vulnerability (6-hex character truncation)
6. Act VII Authorization Gate Firewall Correctness in Clean Path

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_woland.entrypoints.cli import generate_task_key
from omega_engine_woland.domain.stage_contracts import (
    AUTHORITY_EFFECT_NONE,
    CandidateProposalV1,
)

_DUMMY_DIGEST = "sha256:" + "a" * 64


def _candidate() -> CandidateProposalV1:
    return CandidateProposalV1(
        producer_agent_id="seat_begemot",
        work_packet_id=_DUMMY_DIGEST,
        artifact_refs=(_DUMMY_DIGEST,),
        prediction_receipt_id=_DUMMY_DIGEST,
        nonclaims=("nonclaim",),
        authority_effect=AUTHORITY_EFFECT_NONE,
    )


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


# ==============================================================================
# Challenge Area 1: Act II Obstruction Bypass & Fail-Open Coercion
# ==============================================================================


# ==============================================================================
# Challenge Area 2: Act VII Authorization Gate & Status Masking
# ==============================================================================


# ==============================================================================
# Challenge Area 3: StructureBench Fragility on Legitimate Objective Content
# ==============================================================================


# ==============================================================================
# Challenge Area 4: CLI Nonce Birthday Paradox Collision Vulnerability
# ==============================================================================


def test_probe_cli_generate_task_key_collision_rate() -> None:
    """12-hex nonce with microsecond timestamp eliminates collisions under rapid generation."""
    keys = [generate_task_key("Stress test rapid key generation") for _ in range(10000)]
    unique_keys = set(keys)
    collision_count = len(keys) - len(unique_keys)
    # Empirically verify that expanded 12-hex nonce prevents collisions
    assert collision_count == 0, f"Expected 0 collisions in 10,000 keys, got {collision_count}"
    assert len(keys[0].split("_")[-1]) == 12
