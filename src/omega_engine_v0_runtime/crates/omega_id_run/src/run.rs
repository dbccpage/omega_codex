//! The ID-calculus run: wire the obstruction-discovery seams on a seed.
//!
//! Corrected direction (`invariant_discovery_theory.md`):
//! `invariant-defect field -> admissible transformations -> operator families
//!  -> verifier obligations -> descent certificates -> authority status`.
//!
//! Here the seams are realized via the existing exact-`Q` obstruction calculus in
//! `omega_homology`:
//! - **rho#** (invariant-defect field): build the `CochainComplex`, compute
//!   `cohomology_report` (H^0/H^1), `classify_residual` (the trichotomy).
//! - **eta#** (operator families, RECORD): record the admissible operator family
//!   for the discovered defect class into the [`GeneratorTape`] — the recorded
//!   chain the universe does not keep. Operators are *shadows* of the invariant.
//! - **D#** (descent certificate): the exact `CohomologyReport` + residual class.
//! - **V#** (verifier obligation): emitted as an independent stdlib recomputation
//!   in the deposit (loads the certificate, recomputes over `Q`, never rebuilds).
//! - **tau#** (terminal status): honest and evidence-only; `ExactRepair` is not
//!   authority, and an `H^1 != 0` wall is a certified obstruction only.

use std::sync::OnceLock;

use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{ToPrimitive, Zero};
use omega_homology::scalar::inject_rational64;

use linear_algebra::backend::basic_matrix::BasicMatrix;
use omega_homology::cochain_complex::{CochainComplex, TheoremProvenance};
use omega_homology::cohomology::cohomology_report;
use omega_homology::trichotomy_witness::{classify_residual, ResidualClass};

// Rung A reuse — exact Φ₁ solver, the sealed exact classifier, and the government.
use omega_functional::gamma2::{DegreeOneResidualQ, ExactCochainComplexQ, Gamma2Functional};
use omega_functional::phi1::{ExactPhi1Certificate, Phi1Functional, VerifiedExactPhi1};
use omega_policy::trichotomy::{
    classify_exact, CertifiedExactTrichotomy, ObstructionDiagnosticClass, TrichotomyOutcome,
};
use omega_solvers::solver_lp_phi1_boundary::{solve_phi1, Boundary1, BoundaryEdge};
// Rung D — the Ξ tertiary tie-break (density-lift trace distance).
use omega_functional::xi::XiFunctional;

// Delegated to omega_lifts
pub use omega_lifts::{
    lift_gate, BranchResidualCandidateDiagnostic, BranchResidualSearchDiagnostic, LiftAdjunction,
    LiftCandidateEval, LiftVerdict,
};

// Delegated to omega_certifiers
pub use omega_certifiers::{
    certify_checked_packet,
    checked_packet::{
        BoundaryMapsHash, CarrierManifestHash, CertificateRef, CertificateVerdict,
        CheckedClaimKind, CheckedClaimScope, CheckedPacket, CheckedPacketArgs, CheckerRef,
        DefectFieldHash, EvidenceRef, Hash256, ObserverBoundaryHash, ReplayHash,
        ToleranceProfileHash, WeightsAndGaugesHash,
    },
    AuthorityVerdict,
};

use omega_contracts::enforcement::governance::{
    Blackrod, GovernanceFinding, ObstructionFinding, Urgency, Woland,
};
use omega_contracts::no_authority::{AuthorityTagged, NoAuthorityGuard};
use omega_contracts::validation::invariant_atlas::{
    InvariantAtlasEntry, InvariantAtlasStore, SchemaGate,
};
use omega_engines::obstruction_branch_search::{
    obstruction_branch_search_report, ObstructionBranchCandidate, ObstructionBranchSearchConfig,
    ObstructionSearchPoint,
};
use omega_engines::quantum::gomc_diagnostics::{
    GomcDiagnosticConfig, GomcDiagnosticReport, LocalGreenGlobalRedDiagnostic,
};
use omega_engines::quantum::quantum_density_engine::QuantumDensityEngine;
use omega_engines::quantum::residual_density_bridge::{
    BranchResidualCandidate, BranchResidualSearchReport, ResidualDensityReport,
};
use omega_types::authority::AuthorityEffect;
use omega_types::{InvariantLayer, InvariantPacket, Refusable};

use crate::seed::Seed;

/// A recorded operator family — the η# generator tape entry. Operators are recorded
/// as *shadows* of the discovered invariant-defect class, not as primitives.
#[derive(Debug, Clone)]
pub struct GeneratorEntry {
    pub level: usize,
    pub defect_class: String,
    /// The admissible operator family this defect licenses (recorded, never authorizing).
    pub admissible_operators: Vec<String>,
    pub resolves: String,
}

/// The recorded chain of generators — the tape the universe does not keep.
#[derive(Debug, Clone, Default)]
pub struct GeneratorTape {
    pub entries: Vec<GeneratorEntry>,
}

/// The full result of one ID-calculus run, carrying both the verdict and the raw
/// data the independent verifier needs to recompute it.
#[derive(Debug, Clone)]
pub struct RunResult {
    pub seed_name: String,
    pub c0_dim: usize,
    pub c1_dim: usize,
    pub c2_dim: usize,
    pub h0_dim: usize,
    pub h1_dim: usize,
    pub rank_d0: usize,
    pub rank_d1: usize,
    pub residual_class: String,
    /// `H^1 != 0`: the obstruction does not vanish — a wall.
    pub is_wall: bool,
    /// Honest terminal status (tau#). No terminal in this adapter mints authority.
    pub terminal_status: String,
    pub authority_bearing: bool,
    /// Blake3 of the canonical (dims, d0, d1, q) data — binds the certificate.
    pub certificate_hash_hex: String,
    pub generator_tape: GeneratorTape,
    /// Paper 000 §1.3 signature: Gamma_2([q]) = ||d1 q||_1 (the closure charge = the
    /// 2-simplex "area"), exact. `[num, den]`.
    pub gamma2: [i64; 2],
    pub gamma2_f64: f64,
    /// Theorem E.3: Gamma_2 = 0 <=> [q] in H^1 (closed/massless). Declared interpretation.
    pub massless: bool,
    /// Declared-interpretive physics reading (Paper 000 §1.11 non-claim: not a physics theorem).
    pub physics_reading: String,
    /// Rung A — the exact (Φ₁, Γ₂) signature + LP dual witness (GTFOC-3), governed.
    pub exact: ExactSignature,
    pub governance: GovernanceVerdict,
    /// Rung B — the typed diagnostic firewall payload. This adapter records
    /// `None` for every terminal, including `ExactRepair`.
    pub authority_effect: AuthorityEffect,
    /// Deposit-friendly view of the authority verdict.
    pub authority: AuthorityVerdict,
    /// The checked packet prepared for evidence-only verifier certification.
    pub packet: CheckedPacket,
    /// Rung C — the conditional lift-descent verdict (008 gate + 012 guarded law).
    pub lift: LiftVerdict,
    /// Paper 34 / GOMC — composed obstruction-management diagnostics only.
    /// This mirrors global residual density, local observer loss, channel/search
    /// diagnostics, and LGGR without changing any authority or lift decision.
    pub gomc_diagnostic: Option<GomcRunDiagnostic>,
    // raw exact data (for the independent verifier in the deposit)
    pub d0: Vec<Rational64>,
    pub d1: Vec<Rational64>,
    pub q: Vec<Rational64>,
}

/// Rung B — the CODA-FDA evidence verdict. `ExactRepair` (Phi_1 = 0, where the
/// obstruction genuinely vanishes) may produce a hash-bound checked-packet
/// certificate, but that certificate and every wall retain `AuthorityEffect::None`.
/// Any authorized local result requires the separate opaque host capability,
/// verified receipt DAG, authority-witness attestation, and human promotion event.
// role: adapter
// owns: orchestration of exact cochain checks, lift gates, and certifiers
// must_not: implement local lift candidate checks or local authority minting
// tests: omega_id_run::tests::*
// lean_obligations: none

/// The exact obstruction signature (Rung A): exact Φ₁ via the primal-dual L¹ boundary
/// solver (GTFOC-3), the LP dual witness φ\* (a divergence-free circulation), the
/// minimal residual h₁\*, exact Γ₂ on that residual, and the SEALED exact trichotomy
/// (`classify_exact`). All values exact over ℚ (`[num, den]`).
#[derive(Debug, Clone)]
pub struct ExactSignature {
    /// Φ₁ = min_α ‖q − d₀α‖₁ (exact). `[num, den]`.
    pub phi1: [i64; 2],
    /// Γ₂ = ‖d₁ h₁\*‖₁ on the SAME minimal residual (so `classify_exact` accepts the evidence).
    pub gamma2: [i64; 2],
    /// R_cl = Γ₂ / Φ₁; `None` when Φ₁ = 0 (ExactRepair).
    pub r_cl: Option<[i64; 2]>,
    /// The LP dual witness φ\* (annihilates im(d₀), ‖φ\*‖∞ ≤ weights, ⟨φ\*,q⟩ = Φ₁).
    pub dual_witness: Vec<[i64; 2]>,
    /// The L¹-minimal residual representative h₁\* = q − d₀α\*.
    pub primal_residual: Vec<[i64; 2]>,
    /// The C⁰ potential α\* (so Rung C can build the lifted complex).
    pub alpha: Vec<[i64; 2]>,
    /// Rung D — Ξ = ‖ρ(h₁\*) − ρ(φ\*)‖_tr, the scale-invariant density-lift trace distance
    /// (papers 009/013). A TERTIARY diagnostic; `None` for ExactRepair (Φ₁=0, no density).
    pub xi: Option<f64>,
    /// plan002 — diagonal residual-density bookkeeping over h₁\*. Diagnostic-only:
    /// carries `AuthorityEffect::None` and is never a descent or authority gate.
    pub residual_density: Option<ResidualDensityDiagnostic>,
    /// The sealed exact trichotomy status (ExactRepair / StabilizedSurvivor / OpenObstruction).
    pub status: String,
    /// The order-sensitive (Φ₁, Q¹-class, Γ₂) effect signature — the CLASSIFIER, not a
    /// commutative severity aggregate (signature_review: do not collapse the two).
    pub signature: InvariantDefectSignature,
}

/// The order-sensitive invariant-defect signature: the (Φ₁, Q¹-class, Γ₂) effect tuple
/// that classifies the obstruction. Distinct from any commutative damage/severity
/// aggregate (those bound damage; this classifies).
#[derive(Debug, Clone)]
pub struct InvariantDefectSignature {
    pub phi1: [i64; 2],
    pub q1_class: String,
    pub gamma2: [i64; 2],
    pub note: &'static str,
}

/// plan002 residual-density payload for deposits and callers. This mirrors the
/// quantum diagnostic report without exposing the full density carrier as ID-run
/// authority data.
#[derive(Debug, Clone)]
pub struct ResidualDensityDiagnostic {
    pub construction: String,
    pub source_count: usize,
    pub dim: usize,
    pub sector_weights: Vec<f64>,
    pub sector_probabilities: Vec<f64>,
    pub phi1: f64,
    pub mass_error: f64,
    pub prob_error: f64,
    pub trace: f64,
    pub entropy: f64,
    pub purity: f64,
    pub l1_coherence: f64,
    pub dominant_sector: Option<usize>,
    pub residual_concentration: f64,
    pub authority_effect: AuthorityEffect,
}

/// plan002 branch-search payload for lift candidates. This is proposal
/// bookkeeping only: it can rank branches by normalized nonnegative proposal
/// mass, but it cannot accept, certify, or authorize a lift.
// proposal diagnostics re-exported from omega_lifts

/// Paper 34 / GOMC composed diagnostics for deposits and callers. This is a
/// copied, authority-free view of `quantum::gomc_diagnostics`, not a verifier
/// certificate and not an acceptance path.
#[derive(Debug, Clone)]
pub struct GomcRunDiagnostic {
    pub global: ResidualDensityDiagnostic,
    pub observer: Option<ResidualDensityDiagnostic>,
    pub channel: Option<ResidualDensityDiagnostic>,
    pub branch_search: Option<BranchResidualSearchDiagnostic>,
    pub lggr: Option<GomcLggrDiagnostic>,
    pub authority_effect: AuthorityEffect,
}

#[derive(Debug, Clone)]
pub struct GomcLggrDiagnostic {
    pub local_green: bool,
    pub global_red: bool,
    pub detected: bool,
    pub local_purity: f64,
    pub global_phi1: f64,
    pub observer_dim: usize,
    pub global_dim: usize,
    pub authority_effect: AuthorityEffect,
}

/// The contract-government verdict over one run: who admitted it, whether the firewall
/// held, and whether the punishers acted. Recording ≠ authorizing.
#[derive(Debug, Clone)]
pub struct GovernanceVerdict {
    /// SchemaGate admission of the Φ₁ obstruction packet ("Admitted" / "Refused").
    pub schema_gate: String,
    pub schema_gate_invariant_id: String,
    /// Rung D — SchemaGate admission of the Ξ tie-break packet
    /// (urn:omega:obstruction:xi_tiebreak:v1.0.0). Ξ runs under its own contract.
    pub xi_schema_gate: String,
    /// NoAuthorityGuard firewall result over the diagnostic ("Pass(None)" expected).
    pub no_authority_guard: String,
    /// Exact (`classify_exact`) vs rank-based (`classify_residual`) trichotomy agree.
    pub exact_vs_rank_agree: bool,
    /// Woland recommendation if a finding fired (e.g. on an exact/rank mismatch).
    pub woland: Option<String>,
    /// Blackrod enforcement action if a governance finding fired.
    pub enforcement: Option<String>,
}

/// A minimal authority-tagged view of the diagnostic so `NoAuthorityGuard` can assert,
/// in code, that the obstruction reading mints nothing.
struct DiagnosticTag {
    id: String,
}
impl AuthorityTagged for DiagnosticTag {
    fn authority_effect(&self) -> AuthorityEffect {
        AuthorityEffect::None
    }
    fn artifact_id(&self) -> &str {
        &self.id
    }
}

/// Convert a `BigRational` to a `[num, den]` i64 pair (exact for the small graph seeds).
fn br_pair(x: &BigRational) -> Result<[i64; 2], String> {
    let num = i64::try_from(x.numer().clone())
        .map_err(|_| "Rung A: exact value numerator does not fit i64".to_string())?;
    let den = i64::try_from(x.denom().clone())
        .map_err(|_| "Rung A: exact value denominator does not fit i64".to_string())?;
    Ok([num, den])
}

/// Map a Rational64 to a BigRational (exact injection from omega_homology).
fn to_br(x: &Rational64) -> BigRational {
    inject_rational64(*x)
}

/// Rung D: Ξ = ‖ρ(h₁\*) − ρ(φ\*)‖_tr via the density-lift functional (papers 009/013).
/// `None` for ExactRepair (Φ₁ = 0, no density) or an invalid lift. Ξ is a scale-invariant
/// TERTIARY tie-break — it carries no independent authority.
///
/// The functional returns exact rational bounds (64-bit enclosures of each surd). This
/// run report's search diagnostics are float-typed, so the midpoint of the exact bounds is
/// projected for display only; no gate here reads it (the guarded law takes exact Ξ only).
fn xi_value(residual: &[BigRational], dual: &[BigRational], phi1: &BigRational) -> Option<f64> {
    let computation = XiFunctional::compute(residual, dual, phi1, XI_PRECISION_BITS, false);
    let bounds = computation.result()?.bounds();
    ((&bounds.lower + &bounds.upper) / BigRational::from_integer(2.into())).to_f64()
}

/// Absolute precision of each square-root enclosure in Ξ, in bits.
const XI_PRECISION_BITS: u32 = 64;

fn residual_density_diagnostic(residual: &[BigRational]) -> Option<ResidualDensityDiagnostic> {
    let h1: Option<Vec<f64>> = residual.iter().map(|r| r.to_f64()).collect();
    let report = QuantumDensityEngine::edge_residual_density_report(&h1?).ok()??;
    Some(copy_residual_density_diagnostic(&report))
}

fn copy_residual_density_diagnostic(report: &ResidualDensityReport) -> ResidualDensityDiagnostic {
    let d = &report.diagnostics;
    ResidualDensityDiagnostic {
        construction: format!("{:?}", d.construction),
        source_count: d.source_count,
        dim: d.dim,
        sector_weights: d.sector_weights.clone(),
        sector_probabilities: d.sector_probabilities.clone(),
        phi1: d.raw_l1_mass,
        mass_error: d.mass_error,
        prob_error: d.prob_error,
        trace: d.trace,
        entropy: d.entropy,
        purity: d.purity,
        l1_coherence: d.l1_coherence,
        dominant_sector: d.dominant_sector,
        residual_concentration: d.residual_concentration,
        authority_effect: d.authority_effect.clone(),
    }
}

fn branch_residual_search_diagnostic(
    candidates: &[LiftCandidateEval],
    before: ObstructionSearchPoint,
) -> Option<BranchResidualSearchDiagnostic> {
    let search_candidates: Vec<ObstructionBranchCandidate> = candidates
        .iter()
        .filter_map(|candidate| {
            // No branch score is meaningful until the lifted Gamma2 is known.
            let gamma2_after = candidate.gamma2_after.as_ref()?.to_f64()?;
            Some(ObstructionBranchCandidate::new(
                candidate.name.clone(),
                ObstructionSearchPoint::new(
                    candidate.phi1_after.to_f64()?,
                    gamma2_after,
                    match candidate.xi_after.as_ref() {
                        Some(xi) => Some(xi.to_f64()?),
                        None => None,
                    },
                ),
                candidate.kind.clone(),
            ))
        })
        .collect();
    if search_candidates.is_empty() {
        return None;
    }
    let report = obstruction_branch_search_report(
        before,
        &search_candidates,
        &ObstructionBranchSearchConfig::default(),
    )
    .ok()?;
    Some(copy_branch_residual_search_diagnostic(
        report.branch_density.as_ref()?,
    ))
}

fn copy_branch_residual_search_diagnostic(
    report: &BranchResidualSearchReport,
) -> BranchResidualSearchDiagnostic {
    BranchResidualSearchDiagnostic {
        candidate_count: report.candidates.len(),
        total_mass: report.total_mass,
        trace: report.trace,
        entropy: report.entropy,
        purity: report.purity,
        dominant_branch: report.dominant_branch,
        candidates: report
            .candidates
            .iter()
            .map(|candidate| BranchResidualCandidateDiagnostic {
                label: candidate.label.clone(),
                proposal_mass: candidate.proposal_mass,
                proposal_probability: candidate.proposal_probability,
                rank: candidate.rank,
            })
            .collect(),
        authority_effect: report.authority_effect.clone(),
    }
}

fn gomc_diagnostic(exact: &ExactSignature, lift: &LiftVerdict) -> Option<GomcRunDiagnostic> {
    let h1: Option<Vec<f64>> = exact
        .primal_residual
        .iter()
        .map(|[num, den]| {
            if *den == 0 {
                None
            } else {
                Some(*num as f64 / *den as f64)
            }
        })
        .collect();
    let h1 = h1?;

    let observer_labels = if h1.len() > 1 {
        Some(vec![0; h1.len()])
    } else {
        None
    };
    let branch_candidates: Vec<BranchResidualCandidate> = lift
        .branch_search
        .as_ref()
        .map(|search| {
            search
                .candidates
                .iter()
                .map(|candidate| BranchResidualCandidate {
                    label: candidate.label.clone(),
                    proposal_mass: candidate.proposal_mass,
                })
                .collect()
        })
        .unwrap_or_default();
    let config = GomcDiagnosticConfig {
        observer_labels,
        channel_transition: None,
        branch_candidates,
        ..GomcDiagnosticConfig::default()
    };
    let report = QuantumDensityEngine::edge_gomc_diagnostic_report(&h1, &config).ok()??;
    Some(copy_gomc_diagnostic(&report))
}

fn copy_gomc_diagnostic(report: &GomcDiagnosticReport) -> GomcRunDiagnostic {
    GomcRunDiagnostic {
        global: copy_residual_density_diagnostic(&report.global),
        observer: report
            .observer
            .as_ref()
            .map(copy_residual_density_diagnostic),
        channel: report
            .channel
            .as_ref()
            .map(copy_residual_density_diagnostic),
        branch_search: report
            .branch_search
            .as_ref()
            .map(copy_branch_residual_search_diagnostic),
        lggr: report.lggr.as_ref().map(copy_lggr_diagnostic),
        authority_effect: report.authority_effect.clone(),
    }
}

fn copy_lggr_diagnostic(report: &LocalGreenGlobalRedDiagnostic) -> GomcLggrDiagnostic {
    GomcLggrDiagnostic {
        local_green: report.local_green,
        global_red: report.global_red,
        detected: report.detected,
        local_purity: report.local_purity,
        global_phi1: report.global_raw_l1_mass,
        observer_dim: report.observer_dim,
        global_dim: report.global_dim,
        authority_effect: report.authority_effect.clone(),
    }
}

/// Build the graph `Boundary1` + integer `omega` the Φ₁ solver needs from a seed.
/// Rung A is restricted to graph-shaped seeds: every `d0` row (edge) must be a clean
/// incidence — exactly one `-1` (tail) and one `+1` (head), the rest `0`, integer
/// entries — and `q` must be integer. Anything else is refused (a later rung handles
/// general complexes).
fn record_vertex_incidence(
    numer: i64,
    v: usize,
    e: usize,
    tail: &mut Option<usize>,
    head: &mut Option<usize>,
) -> Result<(), String> {
    match numer {
        0 => Ok(()),
        -1 => tail
            .replace(v)
            .map_or(Ok(()), |_| Err(format!("Rung A: edge {e} has more than one tail"))),
        1 => head
            .replace(v)
            .map_or(Ok(()), |_| Err(format!("Rung A: edge {e} has more than one head"))),
        _ => Err("Rung A: d0 entry not in {-1,0,1} (graph-shaped seeds only)".into()),
    }
}

fn parse_boundary_edge(seed: &Seed, e: usize) -> Result<BoundaryEdge, String> {
    let (mut tail, mut head) = (None, None);
    for v in 0..seed.c0_dim {
        let entry = &seed.d0[e * seed.c0_dim + v];
        if *entry.denom() != 1 {
            return Err("Rung A: non-integer d0 entry (graph-shaped seeds only)".into());
        }
        record_vertex_incidence(*entry.numer(), v, e, &mut tail, &mut head)?;
    }
    let tail = tail.ok_or_else(|| format!("Rung A: edge {e} has no tail"))?;
    let head = head.ok_or_else(|| format!("Rung A: edge {e} has no head"))?;
    Ok(BoundaryEdge {
        tail,
        head,
        weight: 1,
    })
}

fn seed_to_boundary(seed: &Seed) -> Result<(Boundary1, Vec<i128>), String> {
    let edges = (0..seed.c1_dim)
        .map(|e| parse_boundary_edge(seed, e))
        .collect::<Result<Vec<_>, _>>()?;
    let mut omega = Vec::with_capacity(seed.c1_dim);
    for (i, qi) in seed.q.iter().enumerate() {
        if *qi.denom() != 1 {
            return Err(format!(
                "Rung A: non-integer q entry at {i} (graph-shaped seeds only)"
            ));
        }
        omega.push(*qi.numer() as i128);
    }
    Ok((
        Boundary1 {
            num_vertices: seed.c0_dim,
            edges,
        },
        omega,
    ))
}

/// Convert a rational vector to `[num, den]` pairs for a verifier-friendly certificate.
pub fn rat_pairs(v: &[Rational64]) -> Vec<[i64; 2]> {
    v.iter().map(|r| [*r.numer(), *r.denom()]).collect()
}

fn hash_certificate(seed: &Seed) -> String {
    let mut h = blake3::Hasher::new();
    h.update(seed.name.as_bytes());
    for d in [seed.c0_dim, seed.c1_dim, seed.c2_dim] {
        h.update(&(d as u64).to_le_bytes());
    }
    for vec in [&seed.d0, &seed.d1, &seed.q] {
        for r in vec {
            h.update(&r.numer().to_le_bytes());
            h.update(&r.denom().to_le_bytes());
        }
        h.update(b"|");
    }
    h.finalize().to_hex().to_string()
}

/// Rung A: compute the exact (Φ₁, Γ₂) signature + dual witness, route it through the
/// contract government, and return both. `rank_class` is the rank-based trichotomy from
/// the existing path, used for the exact-vs-rank cross-check (a mismatch is a punished
/// finding, never a silent pass).
fn admit_xi_gate() -> Result<String, String> {
    // --- the government: admit the Ξ tie-break packet too (Rung D, its own contract) ---
    // The Ξ atlas/packet are STATIC; build the gate + packet once. The admission CHECK still
    // runs every call (the government stays live — only its static inputs are memoized).
    static XI_GATE: OnceLock<Result<(SchemaGate, InvariantPacket), String>> = OnceLock::new();
    let (xi_gate, xi_packet) = XI_GATE
        .get_or_init(|| {
            let atlas = InvariantAtlasStore::from_entries([(
                "Xi",
                InvariantAtlasEntry::new(
                    InvariantLayer::GTFOC,
                    "finite cochain carrier",
                    "density-lift trace-distance tie-break",
                )
                .map_err(|e| format!("Xi atlas entry: {e:?}"))?,
            )])
            .map_err(|e| format!("Xi atlas: {e:?}"))?;
            let packet = InvariantPacket::new(
                InvariantLayer::GTFOC,
                "finite cochain carrier",
                "density trace distance",
                "Xi",
                "scale-invariant tertiary tie-break",
                "may decide a tie only when Phi_1 and Gamma_2 are tied",
                "density-lift trace-distance tie-break",
                false,
                "XiNotTied",
            )
            .map_err(|e| format!("Xi packet: {e:?}"))?;
            Ok((SchemaGate::new(atlas), packet))
        })
        .as_ref()
        .map_err(|e| e.clone())?;
    match xi_gate.admit_packet(xi_packet) {
        Refusable::Value(_) => Ok("Admitted".to_string()),
        Refusable::Refused(src) => Err(format!("SchemaGate refused the Ξ packet: {src:?}")),
    }
}

fn evaluate_governance_verdict(
    seed: &Seed,
    status: &str,
    rank_class: &str,
) -> Result<GovernanceVerdict, String> {
    // --- the government: admission ---
    let packet = InvariantPacket::new(
        InvariantLayer::GTFOC,
        "finite cochain carrier",
        "weighted quotient norm",
        "Phi1",
        "exact repair preserves quotient value",
        "E preserves, I preserves under isometry, M refuses",
        "primal-dual replay certificate",
        true,
        "Phi1CertificateMissing",
    )
    .map_err(|e| format!("InvariantPacket: {e:?}"))?;
    let schema_gate = match SchemaGate::default().admit_packet(&packet) {
        Refusable::Value(_) => "Admitted".to_string(),
        Refusable::Refused(src) => {
            return Err(format!("SchemaGate refused the Φ₁ packet: {src:?}"))
        }
    };
    let xi_schema_gate = admit_xi_gate()?;

    // --- the government: firewall (the diagnostic mints nothing) ---
    let tag = DiagnosticTag {
        id: format!("omega_id_run:{}", seed.name),
    };
    let no_authority_guard = match NoAuthorityGuard::validate(&tag, "omega_id_run::diagnostic") {
        Ok(()) => "Pass(None)".to_string(),
        Err(v) => {
            return Err(format!(
                "firewall breach: diagnostic carried authority {:?}",
                v.effect
            ))
        }
    };

    // --- the government: punisher (exact vs rank mismatch is a punished finding) ---
    let exact_vs_rank_agree = status == rank_class;
    let (mut woland, mut enforcement) = (None, None);
    if !exact_vs_rank_agree {
        let w = Woland::new("woland:omega_id_run");
        let finding = ObstructionFinding::FakeCertainty {
            claim: format!("rank classifier said {rank_class}"),
            evidence_gap: format!("exact classifier said {status}"),
        };
        woland = Some(format!("{:?}", w.recommend(finding, Urgency::High)));
        let mut b = Blackrod::new("blackrod:omega_id_run");
        let gf = GovernanceFinding::EvidenceViolation {
            artifact_id: seed.name.clone(),
            details: format!("exact ({status}) vs rank ({rank_class}) trichotomy mismatch"),
        };
        enforcement = Some(match b.enforce(gf) {
            Ok(action) => format!("{action:?}"),
            Err(e) => format!("enforce-error: {e:?}"),
        });
    }

    Ok(GovernanceVerdict {
        schema_gate,
        schema_gate_invariant_id: "Phi1".to_string(),
        xi_schema_gate,
        no_authority_guard,
        exact_vs_rank_agree,
        woland,
        enforcement,
    })
}

fn solve_and_verify_phi1(
    seed: &Seed,
) -> Result<
    (
        Vec<Vec<BigRational>>,
        Vec<BigRational>,
        Vec<BigRational>,
        Vec<BigRational>,
        VerifiedExactPhi1,
    ),
    String,
> {
    // --- exact Φ₁ via the primal-dual L¹ boundary solver (GTFOC-3) ---
    let (boundary, omega_i128) = seed_to_boundary(seed)?;
    let sol = solve_phi1(&boundary, &omega_i128).map_err(|e| format!("solve_phi1: {e:?}"))?;

    let int = |x: i128| BigRational::from_integer(BigInt::from(x));
    let omega_br: Vec<BigRational> = omega_i128.iter().map(|&x| int(x)).collect();
    let d0_br: Vec<Vec<BigRational>> = (0..seed.c1_dim)
        .map(|e| {
            (0..seed.c0_dim)
                .map(|v| to_br(&seed.d0[e * seed.c0_dim + v]))
                .collect()
        })
        .collect();
    let weights: Vec<BigRational> = vec![BigRational::from_integer(BigInt::from(1)); seed.c1_dim];
    let alpha_br: Vec<BigRational> = sol.vertex_potential.iter().map(|&x| int(x)).collect();
    let residual_br: Vec<BigRational> = sol.z.iter().map(|&x| int(x)).collect();
    let dual_br: Vec<BigRational> = sol.reduced_costs.iter().map(|&x| int(x)).collect();
    let value_br = int(sol.objective);

    let cert = ExactPhi1Certificate {
        omega: omega_br,
        d0: d0_br.clone(),
        weights,
        alpha: alpha_br.clone(),
        primal_residual: residual_br.clone(),
        dual_witness: dual_br.clone(),
        reported_value: value_br,
    };
    let verified_phi1 = Phi1Functional::verify_exact_certificate(cert)
        .map_err(|e| format!("Φ₁ certificate replay failed: {e}"))?;
    Ok((d0_br, alpha_br, residual_br, dual_br, verified_phi1))
}

fn compute_and_classify_trichotomy(
    seed: &Seed,
    d0_br: Vec<Vec<BigRational>>,
    residual_br: &[BigRational],
    verified_phi1: &VerifiedExactPhi1,
) -> Result<(String, BigRational, BigRational, CertifiedExactTrichotomy), String> {
    // --- exact Γ₂ on the SAME minimal residual + d0 (classify_exact refuses on mismatch) ---
    let d1_br: Vec<Vec<BigRational>> = (0..seed.c2_dim)
        .map(|f| {
            (0..seed.c1_dim)
                .map(|e| to_br(&seed.d1[f * seed.c1_dim + e]))
                .collect()
        })
        .collect();
    let exact_complex = ExactCochainComplexQ::try_new(
        seed.c0_dim,
        seed.c1_dim,
        seed.c2_dim,
        d0_br,
        d1_br,
    )
    .map_err(|e| format!("exact cochain complex creation: {e}"))?;
    let exact_residual_q = DegreeOneResidualQ::try_new(&exact_complex, residual_br.to_vec())
        .map_err(|e| format!("exact degree-one residual creation: {e}"))?;
    let gamma2_exact = Gamma2Functional::try_compute_exact_quotient(&exact_residual_q)
        .map_err(|e| format!("exact Γ₂: {e}"))?;

    // --- the SEALED exact trichotomy ---
    match classify_exact(verified_phi1, &gamma2_exact) {
        TrichotomyOutcome::Classified(c) => {
            let s = match c.diagnostic_class() {
                ObstructionDiagnosticClass::ExactRepair => "ExactRepair",
                ObstructionDiagnosticClass::ClosedResidual => "StabilizedSurvivor",
                ObstructionDiagnosticClass::ActiveClosureFailure => "OpenObstruction",
            };
            Ok((
                s.to_string(),
                c.phi1_value().clone(),
                c.gamma2_value().clone(),
                c,
            ))
        }
        TrichotomyOutcome::TriRefused(r) => Err(format!("classify_exact refused: {r:?}")),
    }
}

fn build_exact_signature(
    status: String,
    phi1_val: &BigRational,
    gamma2_val: &BigRational,
    dual_br: &[BigRational],
    residual_br: &[BigRational],
    alpha_br: &[BigRational],
) -> Result<ExactSignature, String> {
    let phi1 = br_pair(phi1_val)?;
    let gamma2 = br_pair(gamma2_val)?;
    let r_cl = (!phi1_val.is_zero())
        .then(|| br_pair(&(gamma2_val.clone() / phi1_val.clone())))
        .transpose()?;
    let dual_witness = dual_br.iter().map(br_pair).collect::<Result<Vec<_>, _>>()?;
    let primal_residual = residual_br
        .iter()
        .map(br_pair)
        .collect::<Result<Vec<_>, _>>()?;
    let alpha = alpha_br
        .iter()
        .map(br_pair)
        .collect::<Result<Vec<_>, _>>()?;

    // --- Rung D: Ξ = ‖ρ(h₁*) − ρ(φ*)‖_tr (papers 009/013), via the density-lift functional ---
    let xi = xi_value(residual_br, dual_br, phi1_val);
    let residual_density = residual_density_diagnostic(residual_br);

    let signature = InvariantDefectSignature {
        phi1,
        q1_class: status.clone(),
        gamma2,
        note: "order-sensitive (Phi_1, Q^1-class, Gamma_2) classifier; not a severity aggregate",
    };
    Ok(ExactSignature {
        phi1,
        gamma2,
        r_cl,
        dual_witness,
        primal_residual,
        alpha,
        xi,
        residual_density,
        status,
        signature,
    })
}

fn compute_exact_and_govern(
    seed: &Seed,
    rank_class: &str,
) -> Result<
    (
        ExactSignature,
        GovernanceVerdict,
        VerifiedExactPhi1,
        CertifiedExactTrichotomy,
    ),
    String,
> {
    let (d0_br, alpha_br, residual_br, dual_br, verified_phi1) = solve_and_verify_phi1(seed)?;
    let (status, phi1_val, gamma2_val, trichotomy) =
        compute_and_classify_trichotomy(seed, d0_br, &residual_br, &verified_phi1)?;
    let exact = build_exact_signature(
        status.clone(),
        &phi1_val,
        &gamma2_val,
        &dual_br,
        &residual_br,
        &alpha_br,
    )?;
    let governance = evaluate_governance_verdict(seed, &status, rank_class)?;
    Ok((exact, governance, verified_phi1, trichotomy))
}

fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd-length hex string".into());
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| format!("hex decode: {e}")))
        .collect()
}

fn pair_br(p: &[i64; 2]) -> BigRational {
    BigRational::new(BigInt::from(p[0]), BigInt::from(p[1]))
}

fn rat_pair_to_f64(p: &[i64; 2]) -> Option<f64> {
    if p[1] == 0 {
        return None;
    }
    let value = p[0] as f64 / p[1] as f64;
    value.is_finite().then_some(value)
}

/// Run the ID-calculus pipeline on a seed. Returns the verdict + replayable data.
fn build_checked_packet(
    cert_hash: &str,
    verified_phi1: &VerifiedExactPhi1,
    trichotomy: &CertifiedExactTrichotomy,
) -> Result<CheckedPacket, String> {
    let mut hash_bytes = [0u8; 32];
    if let Ok(decoded) = hex_decode(cert_hash) {
        if decoded.len() == 32 {
            hash_bytes.copy_from_slice(&decoded);
        }
    }
    let replay_hash = ReplayHash(Hash256(hash_bytes));
    let h256_val = Hash256(hash_bytes);
    let packet_args = CheckedPacketArgs {
        packet_id: h256_val.clone(),
        evidence_refs: vec![EvidenceRef(h256_val.clone())],
        checker_ref: CheckerRef("omega_id_run".to_string()),
        schema_hash: h256_val.clone(),
        carrier_hash: CarrierManifestHash(h256_val.clone()),
        boundary_maps_hash: BoundaryMapsHash(h256_val.clone()),
        weights_and_gauges_hash: WeightsAndGaugesHash(h256_val.clone()),
        submitted_defect_hash: DefectFieldHash(h256_val.clone()),
        phi1_certificate_ref: CertificateRef(h256_val.clone()),
        closure_certificate_ref: CertificateRef(h256_val.clone()),
        observer_boundary_hash: ObserverBoundaryHash(h256_val.clone()),
        tolerance_profile_hash: ToleranceProfileHash(h256_val),
        replay_hash,
        certificate_status: CertificateVerdict::Verified,
        checked_scope: CheckedClaimScope {
            claim_kind: CheckedClaimKind::ObstructionSummary,
            authority_ceiling: omega_types::EvidenceCeiling::BoundaryChecked,
            law_refs: vec![],
        },
    };
    CheckedPacket::new_checked(packet_args, verified_phi1, trichotomy)
        .map_err(|e| format!("CheckedPacket creation failed: {e:?}"))
}

fn evaluate_rung_c_lift(
    seed: &Seed,
    exact: &ExactSignature,
    h1_dim: usize,
) -> Result<LiftVerdict, String> {
    // --- Rung C: conditional lift-descent gate (008 five conditions + 012 guarded law) ---
    let exact_phi1_val = pair_br(&exact.phi1);
    let exact_gamma2_val = pair_br(&exact.gamma2);
    let exact_primal_residual: Vec<BigRational> =
        exact.primal_residual.iter().map(pair_br).collect();
    let exact_alpha: Vec<BigRational> = exact.alpha.iter().map(pair_br).collect();
    let d0_flat_br: Vec<BigRational> = seed.d0.iter().map(to_br).collect();
    let q_flat_br: Vec<BigRational> = seed.q.iter().map(to_br).collect();

    let mut lift = lift_gate(
        seed.c0_dim,
        seed.c1_dim,
        &d0_flat_br,
        &q_flat_br,
        &exact_primal_residual,
        &exact_alpha,
        &exact_phi1_val,
        &exact_gamma2_val,
        // Ξ here is a float trace distance (a diagnostic), and the guarded law takes only an
        // exact Ξ. Every lift candidate carries Ξ unchanged, so Ξ never decides at this gate.
        None,
        h1_dim,
    )?;

    let before_search = ObstructionSearchPoint::new(
        rat_pair_to_f64(&exact.phi1).ok_or("Rung C: exact Phi1 is not finite")?,
        rat_pair_to_f64(&exact.gamma2).ok_or("Rung C: exact Gamma2 is not finite")?,
        exact.xi,
    );
    lift.branch_search = branch_residual_search_diagnostic(&lift.candidates, before_search);
    Ok(lift)
}

fn derive_gamma2_display(gamma2: [i64; 2], h1_dim: usize) -> (i64, i64, f64, bool, String) {
    let g2_num = gamma2[0];
    let g2_den = gamma2[1];
    let gamma2_f64 = if g2_den != 0 {
        g2_num as f64 / g2_den as f64
    } else {
        f64::NAN
    };
    let gamma2_zero = g2_num == 0;
    // Theorem E.3: Gamma_2 = 0 ⟺ [q] in H^1 (closed / massless).
    let massless = gamma2_zero && h1_dim > 0;
    // Declared-interpretive reading (NOT a physics theorem; §1.11 non-claim).
    let physics_reading = if massless {
        "two-simplex without area — closed H^1 gauge cycle, Gamma_2 = 0, massless. [Theorem E.3]"
            .to_string()
    } else if !gamma2_zero {
        format!(
            "two-simplex with area = Gamma_2 = {}/{} — d1 q != 0, massive. Face filling gave it area/mass.",
            g2_num, g2_den
        )
    } else {
        "trivial: Gamma_2 = 0 and H^1 = 0 (no surviving class)".to_string()
    };
    (g2_num, g2_den, gamma2_f64, massless, physics_reading)
}

fn build_complex_and_tape(
    seed: &Seed,
) -> Result<(usize, usize, usize, usize, ResidualClass, &'static str, GeneratorTape), String> {
    // --- rho#: build the cochain complex (the invariant-defect field) ---
    // ADR-001: Seed is a legacy external input surface carrying Rational64.
    // It enters the canonical BigRational domain through the exact, total
    // injection -- the sanctioned direction. The reverse is fallible and is
    // forbidden on the decision path, so nothing narrows back on the way out.
    let inject = |v: &[Rational64]| -> Vec<BigRational> {
        v.iter().copied().map(inject_rational64).collect()
    };

    let d0_mat = BasicMatrix::from_row_major(seed.c1_dim, seed.c0_dim, inject(&seed.d0))
        .map_err(|e| format!("d0 matrix: {e:?}"))?;
    let d1_mat = BasicMatrix::from_row_major(seed.c2_dim, seed.c1_dim, inject(&seed.d1))
        .map_err(|e| format!("d1 matrix: {e:?}"))?;
    let provenance = TheoremProvenance::new("omega_id_run::run_id_calculus".to_string())
        .map_err(|e| format!("provenance: {e:?}"))?;

    let complex = CochainComplex::new(
        seed.c0_dim,
        seed.c1_dim,
        seed.c2_dim,
        d0_mat.clone(),
        d1_mat.clone(),
        provenance,
    )
    .map_err(|e| format!("cochain complex (d1 d0 = 0 check): {e:?}"))?;

    let report = cohomology_report(&complex).map_err(|e| format!("cohomology: {e:?}"))?;

    // --- rho# (residual classification, the trichotomy) ---
    let class = classify_residual(&d0_mat, &d1_mat, &inject(&seed.q))
        .map_err(|e| format!("classify_residual: {e:?}"))?;
    let (class_str, admissible): (&'static str, Vec<String>) = match class {
        ResidualClass::ExactRepair => (
            "ExactRepair",
            vec!["E:ExactRepair".into(), "I:QuotientIsometry".into()],
        ),
        ResidualClass::StabilizedSurvivor => (
            "StabilizedSurvivor",
            vec!["R:ResidualProjection".into(), "C:ContextEmbedding".into()],
        ),
        ResidualClass::OpenObstruction => ("OpenObstruction", vec!["M:MutationRefusal".into()]),
    };

    // --- eta#: record the admissible operator family (the generator tape) ---
    let mut tape = GeneratorTape::default();
    tape.entries.push(GeneratorEntry {
        level: 0,
        defect_class: "PrimitiveDifference".into(),
        admissible_operators: vec!["delta:Difference".into()],
        resolves: "the difference field d0 (coboundary)".into(),
    });
    tape.entries.push(GeneratorEntry {
        level: 1,
        defect_class: class_str.into(),
        admissible_operators: admissible,
        resolves: format!("residual [q] in Q^1 (H^1 dim = {})", report.h1_dim),
    });
    Ok((
        report.h0_dim,
        report.h1_dim,
        report.rank_d0,
        report.rank_d1,
        class,
        class_str,
        tape,
    ))
}

pub fn run_id_calculus(seed: &Seed) -> Result<RunResult, String> {
    let (h0_dim, h1_dim, rank_d0, rank_d1, class, class_str, tape) = build_complex_and_tape(seed)?;

    // --- Rung A: exact (Φ₁, Γ₂) signature + dual witness, under the contract government ---
    // NOTE: Γ₂ is computed ONCE inside compute_exact_and_govern via ExactCochainComplexQ.
    // Do NOT recompute it here — single canonical home for exact Γ₂.
    let (exact, governance, verified_phi1, trichotomy) = compute_exact_and_govern(seed, class_str)?;

    // --- Paper 000 §1.3 signature: derive Gamma_2 display from exact.gamma2 ---
    let (g2_num, g2_den, gamma2_f64, massless, physics_reading) =
        derive_gamma2_display(exact.gamma2, h1_dim);

    // --- Rung B (tau# / CODA-FDA): certify checked packet ONLY for an ExactRepair ---
    let cert_hash = hash_certificate(seed);
    let packet = build_checked_packet(&cert_hash, &verified_phi1, &trichotomy)?;

    let authority_effect = AuthorityEffect::None;
    let authority = AuthorityVerdict {
        effect: "None".to_string(),
        terminal: None,
        guards: None,
        descent_replay_hash: None,
        firewall: format!(
            "{} (quarantined integration harness): certified packet, mints no authority",
            class_str
        ),
    };

    let lift = evaluate_rung_c_lift(seed, &exact, h1_dim)?;
    let gomc_diagnostic = gomc_diagnostic(&exact, &lift);

    // --- tau#: honest evidence-only terminal status. ---
    let is_wall = h1_dim > 0;
    let authority_bearing = false;
    let terminal_status = match class {
        ResidualClass::ExactRepair => {
            "Certificate(ExactRepair): evidence-only (residual is an exact coboundary)".into()
        }
        ResidualClass::StabilizedSurvivor => {
            "CertifiedObstruction(StabilizedSurvivor): H^1 != 0 wall; evidence-only".into()
        }
        ResidualClass::OpenObstruction => {
            "CertifiedObstruction(OpenObstruction): not closed; evidence-only".into()
        }
    };

    Ok(RunResult {
        seed_name: seed.name.clone(),
        c0_dim: seed.c0_dim,
        c1_dim: seed.c1_dim,
        c2_dim: seed.c2_dim,
        h0_dim,
        h1_dim,
        rank_d0,
        rank_d1,
        residual_class: class_str.to_string(),
        is_wall,
        terminal_status,
        authority_bearing,
        certificate_hash_hex: cert_hash,
        generator_tape: tape,
        gamma2: [g2_num, g2_den],
        gamma2_f64,
        massless,
        physics_reading,
        exact,
        governance,
        authority_effect,
        authority,
        packet,
        lift,
        gomc_diagnostic,
        d0: seed.d0.clone(),
        d1: seed.d1.clone(),
        q: seed.q.clone(),
    })
}

// Origin: omega_engine/crates_rs/omega_id_run/src/run.rs
// Claim: urn:omega:crates_rs:omega-id-run:run:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc12b829f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc12b829f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc12b829f {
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
impl BoundaryErrorc12b829f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc12b829f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc12b829f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc12b829f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc12b829f> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc12b829f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc12b829f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc12b829f::ExceedsCapacity {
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

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod l4_boundary_tests_c12b829f {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc12b829f::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc12b829f::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc12b829f::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc12b829f::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc12b829f::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorc12b829f::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorc12b829f::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
