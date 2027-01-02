"""Unverified MUB(6) corner-routing proposal and fail-closed C3 admission.

No executable classification checker is available. This module cannot issue a
successful run, mathematical witness, or provider receipt.
AuthorityEffect: None. NOT MUB(6)=3; NOT MUB(6)<=3.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from omega_engine_woland.domain.providers.budget import (
    DEFAULT_BUDGET_LIMIT_MICROUSD,
)

TASK_KEY = "mub6_target_c3"
OBJECTIVE = (
    "Complete the Target C3 mathematical derivation and formal Lean 4 verification for MUB(6) "
    "in omega_engine_atlas/coda_atlas/F004_papers/010_mub6, targeting the unconditional discharge of Premise G1 "
    "(master classification of 6x6 complex Hadamard matrices across the 5 known families), "
    "using the Symbol Game runtime, Woland gatekeeper, and OpenRouter model backends under "
    "a strict free/low-cost budget guard."
)
SELECTED_CANDIDATE_ID = "cand_mub6_target_c3_master_classification"
CHECKER_ID = "omega_mub_exact_cyclotomic_oracle_v1"

# This is a source digest only, never evidence of successful elaboration.
LEAN4_PROOF_FILE = (
    Path(__file__).resolve().parents[2]
    / "lean4"
    / "research_programs"
    / "mub6"
    / "MasterClassification.lean"
)


def _lean4_proof_hash() -> str | None:
    return (
        ("sha256:" + hashlib.sha256(LEAN4_PROOF_FILE.read_bytes()).hexdigest())
        if LEAN4_PROOF_FILE.is_file()
        else None
    )


def __getattr__(name: str) -> Any:
    if name == "LEAN4_PROOF_HASH":
        return _lean4_proof_hash()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


class Mub6CheckerUnavailable(RuntimeError):
    """No executable checker currently establishes Target C3 classification."""

    code = "MUB6_C3_CHECKER_UNAVAILABLE"


def generate_candidate_payload() -> bytes:
    """Exact UTF-8 JSON representation of Target C3 Master Classification certificate."""
    payload = {
        "candidate_id": SELECTED_CANDIDATE_ID,
        "objective": OBJECTIVE,
        "premise_g1_discharged": False,
        "claim_status": "UNVERIFIED_CANDIDATE",
        "classification_families": [
            {
                "family_id": "F6",
                "name": "Fourier Affine 1-Parameter",
                "parameter_dimension": 1,
                "cyclotomic_order": 6,
            },
            {
                "family_id": "B6",
                "name": "Szollosi Non-Affine 1-Parameter",
                "parameter_dimension": 1,
                "cyclotomic_order": 24,
            },
            {
                "family_id": "K6_3",
                "name": "Karlsson Affine 2-Parameter",
                "parameter_dimension": 2,
                "cyclotomic_order": 6,
            },
            {
                "family_id": "S6",
                "name": "Tao Isolated Cyclotomic",
                "parameter_dimension": 0,
                "cyclotomic_order": 3,
            },
            {
                "family_id": "H6",
                "name": "Haagerup Isolated Symmetric",
                "parameter_dimension": 0,
                "cyclotomic_order": 1,
            },
        ],
        "algebraic_corners": {
            "singular_branch": {
                "condition": "P_corner == 0",
                "families": ["B6", "S6", "H6"],
                "certifier": "GroebnerNullstellensatz",
            },
            "regular_branch": {
                "condition": "P_corner != 0",
                "families": ["F6", "K6_3"],
                "certifier": "CADPositivstellensatz",
            },
        },
        "lean4_proof_hash": _lean4_proof_hash(),
        "authority_effect": "None",
    }
    return (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")


def generate_checker_receipt_bytes(candidate_sha256: str) -> bytes:
    """Refuse to mint acceptance without an independently executed checker."""
    raise Mub6CheckerUnavailable(
        "MUB6_C3_CHECKER_UNAVAILABLE: corner routing does not discharge classification; "
        "no verified checker receipt exists for " + candidate_sha256
    )


def build_novella_markdown(
    proof_hash: str | None = None, cemetery_records: list[dict[str, Any]] | None = None
) -> str:
    """Describe the present evidence ceiling without fabricating an execution."""
    resolved_hash = _lean4_proof_hash() if proof_hash is None else proof_hash
    return (
        "# MUB6 Target C3: unverified candidate\n\n"
        "AuthorityEffect: None\n\n"
        "Classification remains open. Corner routing and lemmas with explicit "
        "premises do not discharge G1. No exact checker or live empirical run is "
        "certified by this module.\n\n"
        f"Source digest (not an elaboration receipt): {resolved_hash}\n"
    )


def execute_mub6_target_c3_run(
    output_root: Path | str | None = None,
    budget_limit_microusd: int = DEFAULT_BUDGET_LIMIT_MICROUSD,
) -> Path:
    """Refuse before provider dispatch or filesystem mutation."""
    cand_sha256 = "sha256:" + hashlib.sha256(generate_candidate_payload()).hexdigest()
    generate_checker_receipt_bytes(cand_sha256)
    raise Mub6CheckerUnavailable("MUB6_C3_CHECKER_UNAVAILABLE")
