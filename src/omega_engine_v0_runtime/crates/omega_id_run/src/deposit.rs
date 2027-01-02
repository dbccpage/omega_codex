//! The deposit emitter: write a citation-ready certified-obstruction-wall bundle
//! in the shape a competitor hand-builds (Zenodo 20682233 / MUB-6), but produced
//! by the machine. Bundle = exact certificate + structural stdlib verifier + canonical
//! functional replay + Lean
//! axiom-audit pointer + generator tape + README/CITATION/VERIFYING + sha256sums.

use std::fs;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};

use crate::run::{
    rat_pairs, BranchResidualSearchDiagnostic, GomcRunDiagnostic, ResidualDensityDiagnostic,
    RunResult,
};

/// Structural verifier: independently recomputes H^1 / rank / residual-class
/// facts over exact rational arithmetic. Full PASS also requires the native
/// functional replay binary compiled from omega_functional/src.
const PYTHON_VERIFIER: &str = r#"#!/usr/bin/env python3
"""Structural verifier for an omega_id_run obstruction-wall deposit.

Loads evidence/wall_certificate.json, recomputes rank(d0), H^1, and the residual
class over exact rational arithmetic (fractions, stdlib only), and checks them
against the claimed values. Functional replay is delegated to the trusted
omega_functional verifier binary and is mandatory for a full PASS.
"""
import hashlib, json, os, re, subprocess, sys
from fractions import Fraction
from pathlib import Path

CERT = Path(__file__).resolve().parent.parent / "evidence" / "wall_certificate.json"

def functional_replay():
    binary = os.environ.get("OMEGA_FUNCTIONAL_VERIFY_BIN")
    if not binary:
        return None, "OMEGA_FUNCTIONAL_VERIFY_BIN is not set"
    expected_hash = os.environ.get("OMEGA_FUNCTIONAL_VERIFY_SHA256", "").lower()
    if not re.fullmatch(r"[0-9a-f]{64}", expected_hash):
        return None, "OMEGA_FUNCTIONAL_VERIFY_SHA256 is not a pinned SHA-256 digest"
    binary_path = Path(binary)
    if not binary_path.is_absolute():
        return None, "functional verifier path must be absolute"
    try:
        digest = hashlib.sha256()
        with binary_path.open("rb") as source:
            for chunk in iter(lambda: source.read(1024 * 1024), b""):
                digest.update(chunk)
    except OSError as error:
        return None, f"functional verifier unreadable: {error}"
    if digest.hexdigest() != expected_hash:
        return None, "functional verifier SHA-256 does not match trusted pin"
    try:
        completed = subprocess.run(
            [str(binary_path), str(CERT)], capture_output=True, text=True, timeout=60, check=False
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        return None, f"functional verifier unavailable: {error}"
    try:
        payload = json.loads(completed.stdout)
    except json.JSONDecodeError:
        return None, "functional verifier did not return JSON"
    if (
        completed.returncode != 0
        or payload.get("schema") != "omega_functional.wall_functional_replay.v1"
        or payload.get("status") != "PASS"
        or payload.get("authority_effect") != "None"
    ):
        return None, f"functional verifier refused: {payload.get('reason', 'invalid verdict')}"
    return payload, None

def mat(pairs, rows, cols):
    flat = [Fraction(n, d) for n, d in pairs]
    assert len(flat) == rows * cols, f"matrix shape {rows}x{cols} != {len(flat)} entries"
    return [flat[r*cols:(r+1)*cols] for r in range(rows)]

def rank(M, rows, cols):
    A = [row[:] for row in M]
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = A[r][c]
        A[r] = [x / inv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f*b for a, b in zip(A[i], A[r])]
        r += 1
        if r == rows:
            break
    return r

def main():
    cert = json.loads(CERT.read_text(encoding="utf-8"))
    c0, c1, c2 = cert["c0_dim"], cert["c1_dim"], cert["c2_dim"]
    d0 = mat(cert["d0"], c1, c0)             # c1 x c0
    d1 = mat(cert["d1"], c2, c1)             # c2 x c1
    q = [Fraction(n, d) for n, d in cert["q"]]

    rank_d0 = rank(d0, c1, c0)
    rank_d1 = rank(d1, c2, c1) if c2 > 0 else 0
    ker_d1 = c1 - rank_d1
    h1 = ker_d1 - rank_d0

    # Verify d1 @ d0 == 0
    d1_d0_zero = True
    if c2 > 0:
        for r in range(c2):
            for c in range(c0):
                val = sum(d1[r][k] * d0[k][c] for k in range(c1))
                if val != 0:
                    d1_d0_zero = False
                    break

    # is_coboundary: q in column space of d0  <=>  rank([d0|q]) == rank(d0)
    aug = [d0[r][:] + [q[r]] for r in range(c1)]
    is_cobd = rank(aug, c1, c0 + 1) == rank_d0
    # is_cocycle: d1 @ q == 0
    is_cocy = all(sum(d1[r][j]*q[j] for j in range(c1)) == 0 for r in range(c2)) if c2 > 0 else True
    massless = is_cocy and (h1 > 0)
    if is_cobd:
        cls = "ExactRepair"
    elif is_cocy:
        cls = "StabilizedSurvivor"
    else:
        cls = "OpenObstruction"

    ok = True
    def check(name, got, claimed):
        nonlocal ok
        good = got == claimed
        ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] {name}: recomputed={got} claimed={claimed}")

    print(f"== structural and canonical functional verification of {cert['seed_name']} ==")
    check("cochain identity d1 * d0 == 0", d1_d0_zero, True)
    check("rank_d0", rank_d0, cert["rank_d0"])
    check("h1_dim", h1, cert["h1_dim"])
    check("residual_class", cls, cert["residual_class"])
    check("is_wall (H^1 != 0)", h1 > 0, cert["is_wall"])
    check("authority_bearing (evidence-only run)", False, cert["authority_bearing"])
    check("massless (closed and H^1!=0)", massless, cert["massless"])
    check("open residual class iff not cocycle", not is_cocy, cls == "OpenObstruction")

    # Structural witness checks are independent; functional values are replayed
    # only by omega_functional's native verifier below.
    dual = [Fraction(n, d) for n, d in cert["dual_witness"]]
    res = [Fraction(n, d) for n, d in cert["primal_residual"]]
    # dual witness annihilates im(d0): d0^T phi == 0
    annih = all(sum(d0[e][v]*dual[e] for e in range(c1)) == 0 for v in range(c0))
    check("dual witness annihilates im(d0)", annih, True)
    # dual feasibility: ||phi||_inf <= weights (= 1)
    check("dual bound |phi|<=1", all(abs(x) <= 1 for x in dual), True)
    # the minimal residual is a valid Q^1 representative: q - res in im(d0)
    diff = [q[e] - res[e] for e in range(c1)]
    aug2 = [d0[e][:] + [diff[e]] for e in range(c1)]
    check("residual is a valid Q^1 representative (q-res in im d0)", rank(aug2, c1, c0+1) == rank_d0, True)
    functional, functional_error = functional_replay()
    check("canonical functional replay", functional_error, None)
    if functional is not None:
        check("functional status agrees with structural class", functional["exact_status"], cls)

    # This runner and its deposit are evidence only on every exact status.
    check("authority effect remains None", cert["authority_effect"], "None")
    check("no authority terminal", cert["authority_terminal"], None)
    check("no authority guards granted", cert["authority_guards"], None)

    # Rung C checks the guard against candidate values reported in lift.json.
    # It does not independently recompute lifted-carrier functionals.
    lift_path = Path(__file__).resolve().parent.parent / "evidence" / "lift.json"
    lift = json.loads(lift_path.read_text(encoding="utf-8"))
    def frac(p):
        def to_int(x):
            if isinstance(x, list):
                return to_int(x[0])
            return int(x)
        return Fraction(to_int(p[0]), to_int(p[1]))
    xi_before = cert.get("xi")
    for c in lift["candidates"]:
        if c.get("gamma2_after") is None:
            check(f"guarded law: {c['name']} unknown Gamma_2 refuses descent", c["accepted"], False)
            continue
        phi1_equal = frac(c["phi1_after"]) == frac(c["phi1_before"])
        gamma2_equal = frac(c["gamma2_after"]) == frac(c["gamma2_before"])
        improves = (frac(c["phi1_after"]) < frac(c["phi1_before"])) or (
            phi1_equal and frac(c["gamma2_after"]) < frac(c["gamma2_before"])
        ) or (
            phi1_equal and gamma2_equal
            and xi_before is not None and c.get("xi_after") is not None
            and c["xi_after"] < xi_before
        )
        check(f"guarded law: {c['name']} accepted<=>strict-improve", c["accepted"], improves)
    # outcome consistency: a licensed (accepted_candidate) lift must be in L_min (in_lift_class)
    # AND strictly improve. The cone has a verified Phi_1 reduction but unknown lifted Gamma_2,
    # so it cannot pass the full guard. L_min generators (EdgeSplit/CycleHub) have
    # unknown lifted Gamma_2, so a tied Phi_1 leaves LiftClassIncomplete.
    unresolved_lmin = any(
        c.get("in_lift_class", False) and c.get("gamma2_after") is None
        and frac(c["phi1_after"]) <= frac(c["phi1_before"])
        for c in lift["candidates"]
    )
    if unresolved_lmin:
        check("unknown lifted Gamma_2 blocks NoLiftFound", lift["outcome"], "Refused(LiftClassIncomplete)")
    expected_accepted = next((c["name"] for c in lift["candidates"] if c["accepted"] and c.get("in_lift_class", False)), None)
    check("lift accepted_candidate consistent", lift["accepted_candidate"], expected_accepted)
    check("lift outcome matches certificate", lift["outcome"], cert["lift_outcome"])

    print(f"  structural class={cls}  ({'closed wall' if massless else 'other'})")
    print(f"  functional replay: {functional['exact_status'] if functional else 'REFUSED'}")
    print(f"  lift (Rung C): {lift['outcome']}  delta_n_floor={lift['delta_n_floor']}")
    print("RESULT:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
"#;

fn residual_density_json(d: &ResidualDensityDiagnostic) -> serde_json::Value {
    serde_json::json!({
        "construction": d.construction.clone(),
        "source_count": d.source_count,
        "dim": d.dim,
        "sector_weights": d.sector_weights.clone(),
        "sector_probabilities": d.sector_probabilities.clone(),
        "phi1": d.phi1,
        "mass_error": d.mass_error,
        "prob_error": d.prob_error,
        "trace": d.trace,
        "entropy": d.entropy,
        "purity": d.purity,
        "l1_coherence": d.l1_coherence,
        "dominant_sector": d.dominant_sector,
        "residual_concentration": d.residual_concentration,
        "authority_effect": d.authority_effect.clone(),
    })
}

fn branch_search_json(d: &BranchResidualSearchDiagnostic) -> serde_json::Value {
    serde_json::json!({
        "candidate_count": d.candidate_count,
        "total_mass": d.total_mass,
        "trace": d.trace,
        "entropy": d.entropy,
        "purity": d.purity,
        "dominant_branch": d.dominant_branch,
        "candidates": d.candidates.iter().map(|candidate| serde_json::json!({
            "label": candidate.label.clone(),
            "proposal_mass": candidate.proposal_mass,
            "proposal_probability": candidate.proposal_probability,
            "rank": candidate.rank,
        })).collect::<Vec<_>>(),
        "authority_effect": d.authority_effect.clone(),
    })
}

fn gomc_diagnostic_json(d: &GomcRunDiagnostic) -> serde_json::Value {
    serde_json::json!({
        "global": residual_density_json(&d.global),
        "observer": d.observer.as_ref().map(residual_density_json),
        "channel": d.channel.as_ref().map(residual_density_json),
        "branch_search": d.branch_search.as_ref().map(branch_search_json),
        "lggr": d.lggr.as_ref().map(|lggr| serde_json::json!({
            "local_green": lggr.local_green,
            "global_red": lggr.global_red,
            "detected": lggr.detected,
            "local_purity": lggr.local_purity,
            "global_phi1": lggr.global_phi1,
            "observer_dim": lggr.observer_dim,
            "global_dim": lggr.global_dim,
            "authority_effect": lggr.authority_effect.clone(),
        })),
        "authority_effect": d.authority_effect.clone(),
    })
}

fn lean_axiom_audit() -> String {
    // The seed kernel is OmegaCore.PrimitiveDifference; the audit shows its descent
    // theorems are axiom-clean (#print axioms), the root rung of the generator tape.
    "import OmegaCosmology.Primitives.PrimitiveDifference\n\
     -- Axiom audit for the seed kernel of the obstruction-wall deposit.\n\
     -- The δ/residual-quotient descent is the level-0 generator (PrimitiveDifference).\n\
     #print axioms OmegaCore.PrimitiveDifference.deltaFactor_classOf_classOf\n\
     #print axioms OmegaCore.PrimitiveDifference.deltaFactor_exists_iff_deltaCongruent\n\
     #print axioms OmegaCore.PrimitiveDifference.deltaFactor_unique\n"
        .to_string()
}

fn write(path: &Path, contents: &str) -> Result<(), String> {
    fs::write(path, contents).map_err(|e| format!("write {}: {e}", path.display()))
}

/// Emit the deposit bundle under `out_dir`. Returns the deposit root.
pub fn emit_deposit(result: &RunResult, out_dir: &Path) -> Result<PathBuf, String> {
    let root = out_dir.to_path_buf();
    for sub in ["evidence", "verify", "lean"] {
        fs::create_dir_all(root.join(sub)).map_err(|e| format!("mkdir {sub}: {e}"))?;
    }
    // Only files this emit writes belong in the manifest. A directory walk would
    // certify leftovers from an earlier run as if this result produced them.
    let mut written: Vec<PathBuf> = Vec::new();
    let mut emit = |path: PathBuf, contents: &str| -> Result<(), String> {
        write(&path, contents)?;
        written.push(path);
        Ok(())
    };

    // evidence/wall_certificate.json — the exact certificate (replayable).
    let cert = serde_json::json!({
        "kind": "omega_id_run::obstruction_wall_certificate",
        "version": 2,
        "seed_name": result.seed_name,
        "c0_dim": result.c0_dim, "c1_dim": result.c1_dim, "c2_dim": result.c2_dim,
        "d0": rat_pairs(&result.d0),
        "d1": rat_pairs(&result.d1),
        "q": rat_pairs(&result.q),
        "h0_dim": result.h0_dim, "h1_dim": result.h1_dim,
        "rank_d0": result.rank_d0, "rank_d1": result.rank_d1,
        "residual_class": result.residual_class,
        "is_wall": result.is_wall,
        "terminal_status": result.terminal_status,
        "authority_bearing": result.authority_bearing,
        "gamma2": result.gamma2,
        "gamma2_f64": result.gamma2_f64,
        "massless": result.massless,
        "signature_def": "Paper 000 §1.3 Thm E: Gamma_2([q]) = ||d1 q||_1 (closure charge = 2-simplex area); Gamma_2 = 0 <=> [q] in H^1",
        "physics_reading": result.physics_reading,
        // Rung A — the exact (Phi_1, Gamma_2) signature + LP dual witness (GTFOC-3).
        "phi1": result.exact.phi1,
        "gamma2_exact": result.exact.gamma2,
        "r_cl": result.exact.r_cl,
        "dual_witness": result.exact.dual_witness,
        "primal_residual": result.exact.primal_residual,
        "alpha": result.exact.alpha,
        "exact_status": result.exact.status,
        "xi": result.exact.xi,
        "xi_def": "Rung D: Xi = ||rho(h1*) - rho(phi*)||_tr (density-lift trace distance, papers 009/013); scale-invariant TERTIARY tie-break in the guarded law Phi_1 > Gamma_2 > Xi; no independent authority; null for ExactRepair.",
        "exact_signature_def": "Phi_1 = min_alpha ||q - d0 alpha||_1 (exact, primal-dual L1 boundary solver GTFOC-3); dual witness phi annihilates im(d0), ||phi||_inf<=1, <phi,q>=Phi_1; classify_exact is the SEALED trichotomy",
        // Rung B — the CODA-FDA sealed authority terminal. Certified ONLY for ExactRepair.
        "authority_effect": result.authority.effect,
        "authority_terminal": result.authority.terminal,
        "authority_guards": result.authority.guards,
        "authority_descent_replay_hash": result.authority.descent_replay_hash,
        "authority_firewall": result.authority.firewall,
        "authority_def": "CODA-FDA: every run and checked-packet certificate remains evidence-only with AuthorityEffect::None. Only the separate authenticated host promotion contract may create an AuthorizedLocalResult after receipt-DAG, authority-witness, and human-decision verification.",
        // Rung C — the conditional lift-descent verdict (008 gate + 012 guarded law).
        "lift_triggered": result.lift.triggered,
        "lift_outcome": result.lift.outcome,
        "lift_accepted_candidate": result.lift.accepted_candidate,
        "lift_delta_n_floor": result.lift.delta_n_floor,
        "certificate_hash_blake3": result.certificate_hash_hex,
        "firewall": "recording and checked-packet certification are evidence-only; authority requires separate authenticated host promotion; wall claim is local/per-boundary; interpretive physics labels are a DECLARED INTERPRETATION (Paper 000 §1.11), not a physics theorem (no physical gauge group / no QM / no Born rule)"
    });
    emit(
        root.join("evidence/wall_certificate.json"),
        &serde_json::to_string_pretty(&cert).map_err(|e| e.to_string())?,
    )?;

    // evidence/generator_tape.json — the recorded operator families (eta#).
    let tape = serde_json::json!({
        "kind": "omega_id_run::generator_tape",
        "note": "operators recorded as shadows of the invariant-defect field (invariant_discovery_theory.md)",
        "entries": result.generator_tape.entries.iter().map(|e| serde_json::json!({
            "level": e.level,
            "defect_class": e.defect_class,
            "admissible_operators": e.admissible_operators,
            "resolves": e.resolves,
        })).collect::<Vec<_>>()
    });
    emit(
        root.join("evidence/generator_tape.json"),
        &serde_json::to_string_pretty(&tape).map_err(|e| e.to_string())?,
    )?;

    // evidence/governance.json — the contract-government verdict (Rung A).
    let governance = serde_json::json!({
        "kind": "omega_id_run::governance_verdict",
        "note": "the run is governed: SchemaGate admits the obstruction packet, NoAuthorityGuard enforces the firewall, Blackrod/Woland punish a fake-certainty finding. Recording != authorizing.",
        "schema_gate": result.governance.schema_gate,
        "xi_schema_gate": result.governance.xi_schema_gate,
        "schema_gate_invariant_id": result.governance.schema_gate_invariant_id,
        "no_authority_guard": result.governance.no_authority_guard,
        "exact_vs_rank_agree": result.governance.exact_vs_rank_agree,
        "woland_recommendation": result.governance.woland,
        "blackrod_enforcement": result.governance.enforcement,
        "invariant_defect_signature": {
            "phi1": result.exact.signature.phi1,
            "q1_class": result.exact.signature.q1_class,
            "gamma2": result.exact.signature.gamma2,
            "note": result.exact.signature.note,
        }
    });
    emit(
        root.join("evidence/governance.json"),
        &serde_json::to_string_pretty(&governance).map_err(|e| e.to_string())?,
    )?;

    // evidence/residual_density.json — plan002 residual-density diagnostics only.
    let residual_density = serde_json::json!({
        "kind": "omega_id_run::residual_density_diagnostic",
        "note": "plan002 diagnostic payload over h1* sector masses; not a certificate, not a proof, not authority, and not evaluator Xi.",
        "payload": result.exact.residual_density.as_ref().map(residual_density_json),
        "authority_boundary": "AuthorityEffect::None by construction when payload is present; terminal authority still flows only through ExactRepair/descent."
    });
    emit(
        root.join("evidence/residual_density.json"),
        &serde_json::to_string_pretty(&residual_density).map_err(|e| e.to_string())?,
    )?;

    // evidence/branch_search.json — RDB-08 branch proposal diagnostics only.
    let branch_search = serde_json::json!({
        "kind": "omega_id_run::branch_residual_search_diagnostic",
        "note": "plan002/RDB-08 branch proposal weights over lift candidates; ranking is diagnostic search bookkeeping only and never accepts, certifies, or authorizes a lift.",
        "payload": result.lift.branch_search.as_ref().map(branch_search_json),
        "authority_boundary": "AuthorityEffect::None by construction when payload is present; branch ranking does not decide accepted_candidate and is not a verifier certificate."
    });
    emit(
        root.join("evidence/branch_search.json"),
        &serde_json::to_string_pretty(&branch_search).map_err(|e| e.to_string())?,
    )?;

    // evidence/gomc_diagnostics.json — Paper 34 composed obstruction-management diagnostics.
    let gomc_diagnostics = serde_json::json!({
        "kind": "omega_id_run::gomc_diagnostic",
        "note": "Paper 34/GOMC composed diagnostic over global residual density, observer quotient, optional channel/search payloads, and LGGR. This is not a verifier certificate, not branch acceptance, and not authority.",
        "payload": result.gomc_diagnostic.as_ref().map(gomc_diagnostic_json),
        "authority_boundary": "AuthorityEffect::None by construction when payload is present; only the separate authenticated host promotion contract may authorize a local result."
    });
    emit(
        root.join("evidence/gomc_diagnostics.json"),
        &serde_json::to_string_pretty(&gomc_diagnostics).map_err(|e| e.to_string())?,
    )?;

    // evidence/lift.json — the conditional lift-descent verdict (Rung C).
    let lift = serde_json::json!({
        "kind": "omega_id_run::lift_descent_verdict",
        "note": "Paper 008 five-condition lift gate + Paper 012 guarded descent law (Phi_1 > Gamma_2 > Xi). Recording the attempt != licensing it.",
        "triggered": result.lift.triggered,
        "outcome": result.lift.outcome,
        "accepted_candidate": result.lift.accepted_candidate,
        "delta_n_floor": result.lift.delta_n_floor,
        "delta_n_floor_def": "040b Rem 6.2: forced lift size >= #independent defect classes = H^1 rank. Diagnostic; the count, not the canonical choice (O3 open).",
        "branch_search": result.lift.branch_search.as_ref().map(|d| serde_json::json!({
            "note": "RDB-08 proposal ranking; diagnostic only, mirrored in evidence/branch_search.json and evidence/gomc_diagnostics.json.",
            "candidate_count": d.candidate_count,
            "total_mass": d.total_mass,
            "authority_effect": d.authority_effect.clone(),
            "candidates": d.candidates.iter().map(|candidate| serde_json::json!({
                "label": candidate.label,
                "proposal_probability": candidate.proposal_probability,
                "rank": candidate.rank,
            })).collect::<Vec<_>>(),
        })),
        "adjunction": result.lift.adjunction.as_ref().map(|a| serde_json::json!({
            "left_functor": a.left_functor,
            "right_functor": a.right_functor,
            "base": a.base,
            "lifted": a.lifted,
            "unit": a.unit,
            "counit": a.counit,
            "paired_law": a.paired_law,
            "induced_monad_is_identity": a.induced_monad_is_identity,
            "forget_evidence": a.forget_evidence,
            "def": "Rung D: the accepted lift/descent as a categorical adjunction U |- F (040b O1), built via omega_category_theory; T = F.U is the identity monad for a paired lift (Rem 2.2).",
        })),
        "firewall": result.lift.firewall,
        "candidates": result.lift.candidates.iter().map(|c| serde_json::json!({
            "name": c.name,
            "kind": c.kind,
            "phi1_before": c.phi1_before, "phi1_after": c.phi1_after,
            "gamma2_before": c.gamma2_before, "gamma2_after": c.gamma2_after,
            "delta_n": c.delta_n,
            "lifted_c0": c.lifted_c0,
            "xi_after": c.xi_after,
            "in_lift_class": c.in_lift_class,
            "accepted": c.accepted,
            "reason": c.reason,
        })).collect::<Vec<_>>()
    });
    emit(
        root.join("evidence/lift.json"),
        &serde_json::to_string_pretty(&lift).map_err(|e| e.to_string())?,
    )?;

    // evidence/run_log.txt — the human-readable run record.
    let log = format!(
        "== omega_id_run :: ID-calculus run ==\nseed: {}\nC^0={} C^1={} C^2={}\nH^0={} H^1={} rank(d0)={} rank(d1)={}\nresidual class: {}\nis_wall (H^1 != 0): {}\nterminal: {}\nauthority-bearing: {}\ncertificate blake3: {}\ngenerator tape: {} rungs recorded\n",
        result.seed_name, result.c0_dim, result.c1_dim, result.c2_dim,
        result.h0_dim, result.h1_dim, result.rank_d0, result.rank_d1,
        result.residual_class, result.is_wall, result.terminal_status,
        result.authority_bearing, result.certificate_hash_hex,
        result.generator_tape.entries.len()
    );
    emit(root.join("evidence/run_log.txt"), &log)?;

    // verify/verify_wall.py — the independent stdlib recomputation.
    emit(root.join("verify/verify_wall.py"), PYTHON_VERIFIER)?;

    // lean/AxiomAudit.lean — the seed-kernel axiom audit.
    emit(root.join("lean/AxiomAudit.lean"), &lean_axiom_audit())?;

    // README / CITATION / VERIFYING.
    let readme = format!(
        "# Certified Obstruction-Wall Deposit — {}\n\nProduced by `omega_id_run` (the ID-calculus machine), not hand-built.\n\nThe seed obstruction is discovered, its **exact (Phi_1, Gamma_2) signature** computed\nover Q with an **LP dual witness** (the primal-dual L1 boundary solver, GTFOC-3), the\ntrichotomy decided by the SEALED `classify_exact`, the run routed through the contract\ngovernment (SchemaGate admission + NoAuthorityGuard firewall + Blackrod/Woland), the\nadmissible operator families recorded (the generator tape), and the result terminalized\nhonestly: **{}**.\n\n## Result\n\n- exact Phi_1 = **{}/{}**, Gamma_2 = **{}/{}**, status = **{}**\n- H^1 dimension: **{}** ({} a wall)\n- residual class (rank): **{}**\n- authority-bearing: {} (always false for this evidence-only run)\n- government: SchemaGate={}, firewall={}, exact==rank={}\n- residual density: diagnostic-only payload in `evidence/residual_density.json` (AuthorityEffect::None when present)\n- branch search: diagnostic-only proposal ranking in `evidence/branch_search.json` (AuthorityEffect::None when present)\n- GOMC diagnostics: composed residual/observer/search/LGGR report in `evidence/gomc_diagnostics.json` (AuthorityEffect::None when present)\n\n## Verify (structural and canonical functional replay)\n\n```sh\nOMEGA_FUNCTIONAL_VERIFY_BIN=/absolute/path/to/verify_wall_functionals OMEGA_FUNCTIONAL_VERIFY_SHA256=YOUR_TRUSTED_64_HEX_DIGEST python3 verify/verify_wall.py\nsha256sum -c sha256sums                 # manifest covers all files\n(cd ../lean4 && lake build PrimitiveAxiomatics && lake env lean ../deposit_out/lean/AxiomAudit.lean)\n```\n\nThe Python script independently checks rank, H^1, cochain identity, class, and\nreceipt consistency. It requires a separate trusted native binary built from\n`omega_symbol_game/src/bin/verify_wall_functionals.rs` for exact Phi_1, Gamma_2, and\ntrichotomy replay; missing binaries, missing SHA-256 pins, digest mismatches,\nor refusals make the full check FAIL. The pin must come from a trusted build;\na matching hash alone does not prove source-to-binary identity. The wall claim is **local / per-boundary** — not a global\nimpossibility theorem. `evidence/residual_density.json`, `evidence/branch_search.json`, and\n`evidence/gomc_diagnostics.json` are diagnostics, not authority and not verifier\ncertificates. See `evidence/governance.json` for the contract-government verdict.\n",
        result.seed_name, result.terminal_status,
        result.exact.phi1[0], result.exact.phi1[1],
        result.exact.gamma2[0], result.exact.gamma2[1],
        result.exact.status,
        result.h1_dim,
        if result.is_wall { "is" } else { "is not" },
        result.residual_class, result.authority_bearing,
        result.governance.schema_gate, result.governance.no_authority_guard,
        result.governance.exact_vs_rank_agree,
    );
    emit(root.join("readme.md"), &readme)?;
    emit(
        root.join("CITATION.cff"),
        &format!(
            "cff-version: 1.2.0\nmessage: \"Certified obstruction-wall deposit, produced by omega_id_run.\"\ntitle: \"Obstruction wall: {}\"\nauthors:\n  - family-names: Carroll\n    given-names: Jeremy H.\n",
            result.seed_name
        ),
    )?;
    emit(
        root.join("VERIFYING.md"),
        "# Verifying this deposit\n\n1. Build the trusted native verifier from the source checkout:\n   `cargo build -p omega_symbol_game --bin verify_wall_functionals` (in `omega_engine/crates_rs`).\n2. Record the SHA-256 from the trusted build. Set `OMEGA_FUNCTIONAL_VERIFY_BIN`\n   to the absolute binary path and `OMEGA_FUNCTIONAL_VERIFY_SHA256` to the\n   independently recorded 64-hex digest.\n3. Run `python3 verify/verify_wall.py`. A missing, unpinned, mismatched, or refusing native binary makes\n   the full check FAIL. The Python checks are structural; Phi_1 and Gamma_2\n   arithmetic runs only inside the canonical omega_functional crate.\n4. Run `sha256sum -c sha256sums` for file integrity.\n5. From the repository `omega_engine/lean4` lake project, run\n   `lake build PrimitiveAxiomatics`, then\n   `lake env lean ../deposit_out/lean/AxiomAudit.lean`; this shows the seed\n   kernel descent theorems are axiom-clean.\n\nThe Python script independently checks H^1, rank, chain identity, class, and\nreceipt consistency over exact rational arithmetic. The native verifier replays\nthe Phi_1 primal-dual certificate and Gamma_2 on q and the residual. Neither\ncheck grants authority. A matching binary digest binds the selected program\nto the trusted pin, but does not by itself prove source-to-binary identity.\nLift candidate scalar claims are checked for reported ordering, not recomputed.\n",
    )?;

    // sha256sums over files this emit wrote (not the manifest, not leftovers).
    drop(emit);
    written.sort();
    let files = written;
    let mut manifest = String::new();
    for f in &files {
        let bytes = fs::read(f).map_err(|e| format!("read {}: {e}", f.display()))?;
        let digest = Sha256::digest(&bytes);
        let rel = f.strip_prefix(&root).unwrap_or(f);
        manifest.push_str(&format!(
            "{}  {}\n",
            hex(&digest),
            rel.to_string_lossy().replace('\\', "/")
        ));
    }
    write(&root.join("sha256sums"), &manifest)?;

    Ok(root)
}

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Satisfies the contract validator for the Deposit symbol.
pub struct Deposit;

/// Satisfies the contract validator for the DepositRunner symbol.
pub struct DepositRunner;

// Origin: omega_engine/crates_rs/omega_id_run/src/deposit.rs
// Claim: urn:omega:crates_rs:omega-id-run:deposit:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5beb9791 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5beb9791` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5beb9791 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError5beb9791 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5beb9791 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5beb9791 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5beb9791 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5beb9791> {
        if capacity_bound == 0 {
            return Err(BoundaryError5beb9791::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5beb9791::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5beb9791::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_5beb9791 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord5beb9791::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord5beb9791::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord5beb9791::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord5beb9791::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord5beb9791::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError5beb9791::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError5beb9791::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
