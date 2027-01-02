"""Wave E/F dual-home combined gates with hash-bound EvidenceOnly receipt.

AuthorityEffect: None. No merge, terminalization, or authority-minting effect.

Protected admission law (OMC Wave F P0):
  A proposal may supply the object under judgment. It may not also supply the
  controlling judge/mutable law and then certify itself ordinary-PASS.

  EVALUATOR_BOUND_TO_ANCHOR  -> eligible for ordinary ok=True (with ratchet+import)
  CANDIDATE_EVALUATOR         -> VERIFIER_RECEIPT_REQUIRED (or POLICY_MIGRATION_PROPOSAL)
  BOOTSTRAP_ONLY              -> never ordinary PASS (explicit bootstrap disposition only)
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, Optional, Sequence

from omega_engine_governance.contracts.dual_home_evidence import (
    build_evidence_receipt,
    hash_evaluator_modules,
    load_policy,
    sha256_file,
)
from omega_engine_governance.contracts.dual_home_import_auditor import (
    audit_playpen,
    playpen_omega_engine_root,
)
from omega_engine_governance.contracts.dual_home_stub_ratchet import (
    baseline_digest,
    baseline_path,
    evaluate_ratchet_default,
    load_baseline,
    _repo_root,
)


def _admission_controls(
    gate_admission: str,
    *,
    policy_migration: bool,
    anchor_ref: str,
) -> tuple[bool, str, list[str]]:
    """Map gate_admission → (admission_ok, disposition, extra violations).

    Ordinary PASS requires EVALUATOR_BOUND_TO_ANCHOR. Candidate/bootstrap never
    green-wash via descriptive labels alone.
    """
    if gate_admission == "EVALUATOR_BOUND_TO_ANCHOR":
        return True, "ORDINARY_PASS_ELIGIBLE", []
    if gate_admission == "CANDIDATE_EVALUATOR":
        if policy_migration:
            return (
                False,
                "POLICY_MIGRATION_PROPOSAL",
                [
                    "POLICY_MIGRATION_PROPOSAL: working-tree evaluator/policy digest "
                    f"differs from {anchor_ref}; proposed law may not certify its own "
                    "admissibility — external reviewer/verifier receipt required "
                    "(not ordinary PASS)"
                ],
            )
        return (
            False,
            "VERIFIER_RECEIPT_REQUIRED",
            [
                "VERIFIER_RECEIPT_REQUIRED: controlling evaluator/policy digest "
                f"differs from {anchor_ref}; candidate branch may not supply the "
                "judge and certify itself green"
            ],
        )
    if gate_admission == "BOOTSTRAP_ONLY":
        return (
            False,
            "BOOTSTRAP_EXPLICIT_ONLY",
            [
                "BOOTSTRAP_ONLY: not eligible for ordinary PASS; explicit bootstrap "
                "disposition only (never ordinary local_ci green)"
            ],
        )
    return (
        False,
        "UNKNOWN_ADMISSION",
        [f"unknown gate_admission: {gate_admission!r}"],
    )


def run_all_gates(
    *,
    anchor_ref: str = "origin/main",
    allow_bootstrap: bool = False,
    policy_migration: bool = False,
    repo_root: Optional[Path] = None,
) -> Dict[str, Any]:
    root = repo_root or _repo_root()
    playpen = playpen_omega_engine_root()

    if not baseline_path().is_file():
        return {
            "authority_effect": "None",
            "ok": False,
            "claim_ceiling": "EvidenceOnly",
            "violations": [f"baseline missing: {baseline_path()}"],
            "stub_ratchet": {"ok": False, "violations": ["baseline missing"]},
            "import_auditor": {"ok": False, "files": []},
            "evidence_receipt": None,
            "admission_disposition": "BASELINE_MISSING",
        }

    try:
        policy = load_policy()
    except Exception as exc:
        return {
            "authority_effect": "None",
            "ok": False,
            "claim_ceiling": "EvidenceOnly",
            "violations": [f"policy load failed: {exc}"],
            "stub_ratchet": {"ok": False, "violations": []},
            "import_auditor": {"ok": False, "files": []},
            "evidence_receipt": None,
            "admission_disposition": "POLICY_LOAD_FAILED",
        }

    packages = tuple(policy.get("packages") or [])
    if not packages:
        from omega_engine_governance.contracts.dual_home_stub_inventory import (
            DEFAULT_PACKAGES,
        )

        packages = DEFAULT_PACKAGES

    baseline = load_baseline()
    b_digest = baseline_digest(baseline)

    ratchet_ok, ratchet_violations, measured = evaluate_ratchet_default(
        packages,
        anchor_ref=anchor_ref,
        allow_bootstrap=allow_bootstrap,
    )
    import_ok, audits, import_report = audit_playpen(root=playpen, packages=packages)

    # Hash audited targets
    audited_hashes: Dict[str, str] = {}
    for a in audits:
        p = playpen / a.rel_path
        h = sha256_file(p)
        if h:
            audited_hashes[a.rel_path] = h

    evaluator_rels = list(policy.get("evaluator_modules") or [])
    evaluator_head = hash_evaluator_modules(root, evaluator_rels, ref=None)
    evaluator_anchor = hash_evaluator_modules(root, evaluator_rels, ref=anchor_ref)

    # Measurement layer (object under judgment)
    measure_ok = ratchet_ok and import_ok
    violations = list(ratchet_violations)
    for a in audits:
        if not a.ok:
            for issue in a.issues:
                violations.append(f"{a.rel_path}: {issue}")

    # Provisional receipt so gate_admission is classified before ok is finalized.
    provisional_receipt = build_evidence_receipt(
        repo_root=root,
        policy=policy,
        baseline_digest=b_digest,
        ok=False,  # filled after admission control
        violations=violations,
        audited_target_hashes=audited_hashes,
        dependency_set=import_report.get("dependency_set") or [],
        evaluator_head=evaluator_head,
        evaluator_anchor=evaluator_anchor,
        anchor_ref=anchor_ref,
        allow_bootstrap=allow_bootstrap,
        ratchet_report={
            "ok": ratchet_ok,
            "violations": ratchet_violations,
            "measured": measured,
        },
        import_report={
            "ok": import_ok,
            "claim": import_report.get("claim"),
            "forbidden_stub_module_count": import_report.get(
                "forbidden_stub_module_count"
            ),
            "target_count": import_report.get("target_count"),
            "files": [
                {
                    "rel_path": a.rel_path,
                    "ok": a.ok,
                    "issues": a.issues,
                    "discovered_via": a.discovered_via,
                    "role": a.role,
                    "delegated_symbols": a.delegated_symbols,
                    "diagnostics": a.diagnostics,
                }
                for a in audits
            ],
        },
    )

    gate_admission = str(provisional_receipt.get("gate_admission") or "")
    admission_ok, disposition, admission_violations = _admission_controls(
        gate_admission,
        policy_migration=policy_migration,
        anchor_ref=anchor_ref,
    )
    violations = list(violations) + admission_violations

    # Ordinary PASS requires measure_ok AND externally anchored controlling judge.
    ok = bool(measure_ok and admission_ok)

    # Rebuild receipt with final ok + full violations (digest rebinds).
    receipt = build_evidence_receipt(
        repo_root=root,
        policy=policy,
        baseline_digest=b_digest,
        ok=ok,
        violations=violations,
        audited_target_hashes=audited_hashes,
        dependency_set=import_report.get("dependency_set") or [],
        evaluator_head=evaluator_head,
        evaluator_anchor=evaluator_anchor,
        anchor_ref=anchor_ref,
        allow_bootstrap=allow_bootstrap,
        ratchet_report={
            "ok": ratchet_ok,
            "violations": ratchet_violations,
            "measured": measured,
        },
        import_report={
            "ok": import_ok,
            "claim": import_report.get("claim"),
            "forbidden_stub_module_count": import_report.get(
                "forbidden_stub_module_count"
            ),
            "target_count": import_report.get("target_count"),
            "files": provisional_receipt["import_auditor"]["files"],
        },
    )
    receipt["admission_disposition"] = disposition
    receipt["measure_ok"] = measure_ok
    receipt["admission_ok"] = admission_ok
    receipt["policy_migration"] = bool(policy_migration)
    # Rebind digest after attaching disposition fields.
    body = {k: v for k, v in receipt.items() if k != "receipt_digest"}
    from omega_engine_governance.contracts.dual_home_evidence import (
        sha256_json,
    )

    receipt["receipt_digest"] = sha256_json(body)

    wave = policy.get("wave")
    return {
        "authority_effect": "None",
        "claim_ceiling": "EvidenceOnly",
        "ok": ok,
        "measure_ok": measure_ok,
        "admission_ok": admission_ok,
        "admission_disposition": disposition,
        "violations": violations,
        "policy_version": policy.get("policy_version"),
        "wave": wave,
        "stub_ratchet": {
            "ok": ratchet_ok,
            "violations": ratchet_violations,
            "measured": measured,
        },
        "import_auditor": {
            "ok": import_ok,
            "claim": import_report.get("claim"),
            "files": receipt["import_auditor"]["files"],
        },
        "evidence_receipt": receipt,
        # Dual-home campaign admission remains incomplete (not GlobalGreen / FFI).
        "wave_status": "NOT_COMPLETE",
        "wave_e_status": "NOT_COMPLETE",  # legacy alias for older readers
        "prototype_status": "USEFUL_DIAGNOSTIC",
        "gate_admission": receipt.get("gate_admission"),
        "policy_migration": bool(policy_migration),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Dual-home gates (combined; wave from policy)"
    )
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--anchor-ref", default="origin/main")
    parser.add_argument(
        "--allow-bootstrap",
        action="store_true",
        help=(
            "Emergency only when anchor baseline/evaluator missing. "
            "Does not mint ordinary PASS (BOOTSTRAP_ONLY disposition)."
        ),
    )
    parser.add_argument(
        "--policy-migration",
        action="store_true",
        help=(
            "Typed policy-migration lane: records POLICY_MIGRATION_PROPOSAL when "
            "evaluator/policy digests differ. Still not ordinary PASS."
        ),
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    result = run_all_gates(
        anchor_ref=args.anchor_ref,
        allow_bootstrap=args.allow_bootstrap,
        policy_migration=args.policy_migration,
    )
    if args.json:
        json.dump(result, sys.stdout, indent=2)
        sys.stdout.write("\n")
    else:
        print("dual_home_gates: " + ("PASS" if result["ok"] else "FAIL"))
        print(f"  policy_version: {result.get('policy_version')}")
        print(f"  wave: {result.get('wave')}")
        print(f"  gate_admission: {result.get('gate_admission')}")
        print(f"  admission_disposition: {result.get('admission_disposition')}")
        print(f"  measure_ok: {result.get('measure_ok')}")
        print(f"  admission_ok: {result.get('admission_ok')}")
        print(f"  wave_status: {result.get('wave_status')}")
        er = result.get("evidence_receipt") or {}
        print(f"  receipt_digest: {er.get('receipt_digest')}")
        print(f"  evaluator_locus: {er.get('evaluator_locus')}")
        print(f"  base_sha: {er.get('base_sha')}")
        print(f"  head_sha: {er.get('head_sha')}")
        print(
            "  stub_ratchet:",
            "PASS" if result["stub_ratchet"]["ok"] else "FAIL",
        )
        for v in result["stub_ratchet"].get("violations", []):
            print(f"    - {v}")
        print(
            "  import_auditor:",
            "PASS" if result["import_auditor"]["ok"] else "FAIL",
        )
        for f in result["import_auditor"].get("files", []):
            if not f["ok"]:
                print(f"    - {f['rel_path']}: {f['issues']}")
        for v in (result.get("violations") or [])[:12]:
            if "VERIFIER_RECEIPT" in v or "BOOTSTRAP" in v or "POLICY_MIGRATION" in v:
                print(f"  - {v}")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())


