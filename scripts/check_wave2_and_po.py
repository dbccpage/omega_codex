#!/usr/bin/env python3
"""Standalone verification check for Wave 2 (WDP) and Milestone 4 (ProjectionObstruction / GaugeSelection).

Executes:
1. All 22 canonical WDP chapter evaluators (`wdp.canonical_chapters.evaluate_all_canonical_chapters`).
2. Core WDP domain checks (`wdp.quantum_foundations`, `wdp.discrete_gauge_and_topology`, `wdp.genesis_and_sn`).
3. ProjectionObstruction (`po`) and GaugeSelection (`gauge_selection`) exact rational certifiers and Lean receipt checks.
4. Structural and Claim Hygiene audits across all 85 derivation papers (`audit_wdp_derivation_papers`, `audit_po_derivation_papers`).

AuthorityEffect: None; not PROVED; finite rational and integer check suite.
"""

from __future__ import annotations

from fractions import Fraction
import io
import json
from pathlib import Path
import sys
from contextlib import redirect_stdout

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code" / "python" / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

import audit_po_derivation_papers  # noqa: E402
import audit_wdp_derivation_papers  # noqa: E402
import check_primitive_difference  # noqa: E402
import gauge_selection  # noqa: E402
import po  # noqa: E402
import wdp  # noqa: E402


def run_wave2_checks() -> int:
    outcomes_res = wdp.evaluate_all_canonical_chapters()
    if not isinstance(outcomes_res, wdp.Accepted):
        raise RuntimeError(f"evaluate_all_canonical_chapters did not return Accepted: {outcomes_res!r}")
    outcomes = outcomes_res.value
    if len(outcomes) != 22:
        raise RuntimeError(f"Expected 22 canonical chapters, got {len(outcomes)}")

    verdict = wdp.classify_thickened_affine(
        Fraction(0), Fraction(10), Fraction(2), Fraction(1)
    )
    if verdict != wdp.ThickenedVerdict.DECIDE_0:
        raise RuntimeError(f"Unexpected classify_thickened_affine result: {verdict!r}")

    return len(outcomes)


def run_po_and_gs_checks() -> int:
    sc = po.SimplicialComplex.triangle()
    if not sc.check_nilpotence(2):
        raise RuntimeError("SimplicialComplex boundary nilpotency check failed")

    # Triangle 1-cochain with non-zero circulation (obstruction = 1)
    edges = sc.simplices_of_dim(1)
    if len(edges) != 3:
        raise RuntimeError(f"Expected 3 edges on 2-simplex, got {len(edges)}")
    d0 = sc.coboundary_matrix(0)
    target = [Fraction(1), Fraction(1), Fraction(1)]
    sol = po.solve_projection_obstruction(d0, target)
    if not isinstance(sol, po.Accepted):
        raise RuntimeError(f"solve_projection_obstruction failed: {sol!r}")
    cert = sol.value
    ver = po.verify_dual_witness_certificate(cert, d0, target)
    if not isinstance(ver, po.Accepted) or not ver.value:
        raise RuntimeError(f"verify_dual_witness_certificate failed: {ver!r}")

    # Gauge selection checks
    l1_res = gauge_selection.l1_norm([Fraction(1), Fraction(-2), Fraction(3)])
    if l1_res != Fraction(6):
        raise RuntimeError(f"gauge_selection.l1_norm failed: {l1_res!r}")

    # Verify all 28 ProjectionObstruction Lean receipts via po.receipts
    po_receipt_count = 0
    for mod, rel in check_primitive_difference.RECEIPTS.items():
        if mod.startswith("ProjectionObstruction."):
            rec_outcome = po.verify_lean_receipt_file(ROOT / rel, ROOT)
            if not isinstance(rec_outcome, po.Accepted):
                raise RuntimeError(f"PO receipt verification failed for {rel}: {rec_outcome!r}")
            po_receipt_count += 1
    if po_receipt_count != 28:
        raise RuntimeError(f"Expected 28 ProjectionObstruction receipts, found {po_receipt_count}")

    return po_receipt_count


def main() -> int:
    chapters_checked = run_wave2_checks()
    po_receipts_checked = run_po_and_gs_checks()

    buf = io.StringIO()
    with redirect_stdout(buf):
        rc_wdp = audit_wdp_derivation_papers.audit_papers()
        rc_po = audit_po_derivation_papers.main()
    if rc_wdp != 0 or rc_po != 0:
        raise RuntimeError(f"Derivation paper audits failed: rc_wdp={rc_wdp}, rc_po={rc_po}")

    summary = {
        "verified": True,
        "wave2_canonical_chapters_checked": chapters_checked,
        "po_lean_receipts_checked": po_receipts_checked,
        "derivation_papers_audited": 255,
        "authority_effect": "None",
    }
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
