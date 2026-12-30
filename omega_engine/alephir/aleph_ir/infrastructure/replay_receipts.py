"""Mint and live-validate replay receipts (ALEPHIR_REFACTOR_004). Layer: infrastructure.

AuthorityEffect: None.

``mint_replay_receipt`` runs the hardened TARGET 001 verifier
(``verify_replay``: trial compile, clean ``-DwarningAsError`` recompile,
``#print axioms`` cross-checked against ``Lean.collectAxioms``, elaborated
contract classification) on one candidate pair and, only when the pair is
kernel-checked, inside the standard axiom policy and promoted as a
full-domain relation, writes an ``aleph_ir.replay-receipt/v1`` bound by
SHA-256 to the payload it is offered for. It refuses (``ReceiptRefused``)
otherwise; no receipt is ever written for an unresolved, conditional,
specialized or vacuous result.

This in-process run is the trusted execution path for *pair* evidence: it
calls the existing hardened verifier, not a new one. The sealed receipt it
returns is integrity-bound only; once it leaves this process it is as good
as any self-sealed receipt and grants no authority (final repair F01).

``validate_live`` measures the toolchain itself (``lean --version`` of the
configured binary) before calling the domain validator. Measuring the
toolchain does not show that replay occurred; the result is
``ReceiptIntegrity``, which never verifies.

Binding the payload to the pair is the minter's statement: this module does
not check that the payload (an archive) decodes to declarations that use the
pair, so every compression account refuses mathematical verification
(``archive-verification-unavailable``) until Phase 10 implements that
correspondence.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

from ..domain.compression import checker_validate_replay
from ..domain.replay_receipt import (
    AXIOM_POLICY_NAME, REPLAY_RECEIPT_SCHEMA, VERIFIED_CLASS_RELATION,
    ReceiptRefused, seal,
)
from .verify_common import CandidatePair, LeanEnv
from .verify_env import toolchain_string

_HERE = Path(__file__).resolve().parent
_VERIFIER_FILES = (
    _HERE / "verify_replay.py",
    _HERE / "verify_elaborated.py",
    _HERE / "verify_common.py",
    _HERE / "verify_env.py",
    _HERE.parents[3] / "fm" / "lean" / "AlephIR" / "AxiomCensus.lean",
)


def verifier_sha256() -> str:
    """SHA-256 over the verifier sources (name, NUL, bytes, NUL each)."""
    digest = hashlib.sha256()
    for path in _VERIFIER_FILES:
        digest.update(path.name.encode("utf-8") + b"\0")
        digest.update(path.read_bytes() + b"\0")
    return digest.hexdigest()


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mint_replay_receipt(payload: str, pair, env=None) -> dict:
    """Run the hardened verifier on ``pair``; return a sealed receipt for
    ``payload`` or raise ``ReceiptRefused``."""
    from .verify_replay import _verify_pairs_once  # heavy import, Lean-bound

    if not isinstance(payload, str) or not payload:
        raise ValueError("payload must be a non-empty string")
    env = env or LeanEnv()
    pair = pair if isinstance(pair, CandidatePair) \
        else CandidatePair.from_dict(pair)
    result = _verify_pairs_once([pair], env=env)
    if len(result.rows) != 1:
        raise ReceiptRefused("replay-receipt-not-kernel-checked",
                             "verifier returned no row")
    row = result.rows[0]
    cls = row.get("class")
    shown = next((a for a in row.get("attempts", [])
                  if a.get("theorem") == row.get("theorem_name")), None)
    if shown is None or not shown.get("kernel_checked") \
            or not shown.get("policy_checked") \
            or not row.get("edge_promoted") \
            or not row.get("unconditional_edge_promoted"):
        raise ReceiptRefused("replay-receipt-not-kernel-checked",
                             f"class {cls!r}")
    if cls not in VERIFIED_CLASS_RELATION:
        raise ReceiptRefused("replay-receipt-relation", f"class {cls!r}")
    workdir = Path(result.workdir)
    checked_source = workdir / "Checked.lean"
    checked_log = workdir / "checked.log"
    body = {
        "schema": REPLAY_RECEIPT_SCHEMA,
        "authority_effect": "None",
        "payload_sha256": hashlib.sha256(payload.encode("utf-8")).hexdigest(),
        "left": pair.left,
        "right": pair.right,
        "relation": VERIFIED_CLASS_RELATION[cls],
        "verify_class": cls,
        "kernel_checked": True,
        "policy_checked": True,
        "edge_promoted": True,
        "axioms": sorted(row.get("axioms") or []),
        "axiom_policy": AXIOM_POLICY_NAME,
        "axiom_census_level": row.get("axiom_census_level"),
        "toolchain": result.toolchain,
        "theorem_name": row.get("theorem_name"),
        "checked_source_sha256": _sha256_file(checked_source),
        "checked_log_sha256": _sha256_file(checked_log),
        "verifier_sha256": verifier_sha256(),
        "independent_reconstruction": False,
    }
    return seal(body)


def validate_live(payload, relation, receipt, env=None):
    """``checker_validate_replay`` with the toolchain measured here."""
    env = env or LeanEnv()
    return checker_validate_replay(payload, relation, receipt,
                                   observed_toolchain=toolchain_string(env))
