//! Stage 4: The Sieve.
//!
//! Explicitly separates three non-interchangeable layers:
//! - 4a. Spectral SBE (`sbe_process` + `CRFTensor`): diagnostic telemetry only
//!       (`purity_is_not_correctness = true`, NEVER fed into `gate()`).
//! - 4b. Renormalization & active antibodies (`symbol_wire::renormalize`):
//!       antibody match routes (`Refuse` obstructs, `Repair` blocks verification);
//!       open protected-demand residual blocks verification.
//! - 4c. Canonical terminal gate (`domain::gate::gate`): routes to
//!       `GardenDoor::LeftConsolidate` (`Accept`) or `GardenDoor::RightReplace` (`Reject`).
//!
//! Custody (R01): Stage 4 rechecks that the forge outcome's candidate hash
//! and envelope fingerprint still match the handoff/candidate presented
//! here; a modified candidate or substituted envelope downgrades any Pass
//! to inconclusive. Only a candidate-bound, non-synthetic host checker
//! verdict can reach `Verified`/`LeftConsolidate`.
//!
//! Synthetic semantics (R04), kept distinct:
//! - Candidate origin: recorded on the admitted slip. A synthetic
//!   candidate whose stated claim is checked by a real exact host checker
//!   can establish that statement; terminal `Verified` then means exactly
//!   "bound claim checked by host checker", nothing about discovery or
//!   research status (always `NotEstablished`).
//! - Evidence origin: a synthetic checker asserting PASS establishes
//!   nothing and is downgraded to inconclusive, never `Verified`.

use crate::app::entryway::EntrywayHandoff;
use crate::app::forge::{CandidateCustody, ForgeOutcome};
use crate::domain::gate::{gate, Disposition, GateInput, GateOutput, HarnessVerdict};
use crate::domain::status::{ExecutionOrigin, Outcome, ReplayLevel, StatusFields};
use crate::symbol_wire::{
    renormalize, AntibodyRegistry, Commitments, Demand, Refusal as WireRefusal, Route,
};
use crate::white_barn::{compute_crf_tensor, sbe_process, CRFTensor, SBEProcessResult};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GardenDoor {
    LeftConsolidate,
    RightReplace,
}

#[derive(Clone, Debug)]
pub struct SieveVerdict {
    // Layer 4a (diagnostic only)
    pub prompt_sbe: SBEProcessResult,
    pub candidate_sbe: SBEProcessResult,
    pub crf_tensor: Option<CRFTensor>,
    pub purity_is_not_correctness: bool,

    // Layer 4b (active antibodies + protected-demand renormalization)
    pub renormalization: Option<Result<Commitments, WireRefusal>>,
    pub antibody_hit: Option<(String, Route)>,

    // Layer 4c (canonical host terminal gate + independent status fields)
    pub gate: GateOutput,
    pub downgrade_reason: Option<&'static str>,
    pub status: StatusFields,
    /// Origin of candidate generation (from the admitted slip).
    pub candidate_origin: ExecutionOrigin,
    /// Origin of verification evidence: `Host` for a real checker,
    /// `Synthetic` for an asserted synthetic verdict, candidate origin
    /// when no verification ran.
    pub evidence_origin: ExecutionOrigin,
    pub custody: CandidateCustody,
    pub route_door: GardenDoor,
    pub authority_effect: Option<()>,
}

pub fn run_sieve(
    handoff: &EntrywayHandoff,
    forge: &ForgeOutcome,
    demand: Option<&Demand>,
    antibodies: &AntibodyRegistry,
    has_host_accountant: bool,
    budget_exhausted: bool,
    stalled: bool,
) -> SieveVerdict {
    // --- Layer 4a: Spectral SBE diagnostic (NEVER enters gate()) ---
    let prompt_sbe = sbe_process(handoff.slip().slip_text(), "sieve_prompt", None);
    let candidate_sbe = sbe_process(&forge.begemot_reply.text, "sieve_candidate", None);
    let crf_tensor = match (forge.woland_phi, forge.woland_h1_dimension) {
        (Some(phi), Some(h1)) if h1 > 0 && phi.floor > 0 => {
            Some(compute_crf_tensor(f64::from(phi.floor), true))
        }
        _ => None,
    };

    // --- Layer 4b: Active antibody + protected-demand renormalization ---
    let (renormalization, antibody_hit) = match demand {
        Some(d) => {
            let res = renormalize(&forge.begemot_reply.text, d, antibodies);
            let hit = match &res {
                Err(WireRefusal::Antibody { name, route }) => Some((name.clone(), *route)),
                _ => None,
            };
            (Some(res), hit)
        }
        None => {
            let hit = antibodies
                .check(&forge.begemot_reply.text)
                .map(|ab| (ab.name.clone(), ab.route));
            (None, hit)
        }
    };

    // --- Layer 4c: Canonical host gate ---
    let mut downgrade_reason = None;
    let mut effective_reject = forge.adjudication.effective_reject;

    if matches!(antibody_hit, Some((_, Route::Refuse))) {
        effective_reject = true;
    }

    // Custody recheck (R01): candidate/envelope presented here must be the
    // ones the forge bound its verification to.
    let custody_intact = forge.envelope_sha256 == handoff.slip().envelope_sha256()
        && forge.candidate_sha256 == crate::sha256_hex(forge.begemot_reply.text.as_bytes());

    let candidate_origin = handoff.slip().candidate_origin();
    let (mut verdict, evidence_origin) = match &forge.verification {
        Some(res)
            if res.synthetic
                || res.provenance()
                    != crate::domain::verification::ResultProvenance::HostChecked =>
        {
            downgrade_reason = Some("synthetic_plumbing_only");
            (HarnessVerdict::Inconclusive, ExecutionOrigin::Synthetic)
        }
        Some(_) if forge.custody != CandidateCustody::BoundToCandidate => {
            downgrade_reason = Some("verification_unbound_to_candidate");
            (HarnessVerdict::Inconclusive, ExecutionOrigin::Host)
        }
        Some(_) if !custody_intact => {
            downgrade_reason = Some("custody_substituted_after_forge");
            (HarnessVerdict::Inconclusive, ExecutionOrigin::Host)
        }
        Some(res) => (res.verdict, ExecutionOrigin::Host),
        None => (HarnessVerdict::None, candidate_origin),
    };

    if verdict == HarnessVerdict::Pass && !has_host_accountant {
        verdict = HarnessVerdict::Inconclusive;
        downgrade_reason = Some("host_accounting_absent");
    }

    if matches!(antibody_hit, Some((_, Route::Repair))) {
        if verdict == HarnessVerdict::Pass {
            verdict = HarnessVerdict::Inconclusive;
        }
        downgrade_reason = Some("antibody_repair_required");
    } else if matches!(renormalization, Some(Err(WireRefusal::ResidualOpen { .. }))) {
        if verdict == HarnessVerdict::Pass {
            verdict = HarnessVerdict::Inconclusive;
        }
        downgrade_reason = Some("protected_demand_residual_open");
    }

    let gate_out = gate(GateInput {
        harness_verdict: verdict,
        effective_reject,
        // Budget exhaustion is never VERIFIED: it must reach the gate
        // unmasked, including when the harness verdict is Pass.
        budget_exhausted,
        stalled,
        // RN-015: no obligation record reaches this call; the
        // protected-demand residual above is carried by the verdict
        // downgrade, so a success here never conceals it.
        open_obligation: false,
    });

    // Status classification follows the evidence origin, not candidate
    // origin (R04): a host-checked statement is established as checked
    // whoever generated the candidate; research status never promotes.
    let outcome = forge
        .verification
        .as_ref()
        .map(|v| v.status.reported_outcome())
        .unwrap_or(Outcome::Inconclusive);
    let status = StatusFields::for_run(outcome, evidence_origin, ReplayLevel::NotReplayed);

    let route_door = if gate_out.host_disposition == Disposition::Accept {
        GardenDoor::LeftConsolidate
    } else {
        GardenDoor::RightReplace
    };

    SieveVerdict {
        prompt_sbe,
        candidate_sbe,
        crf_tensor,
        purity_is_not_correctness: true,
        renormalization,
        antibody_hit,
        gate: gate_out,
        downgrade_reason,
        status,
        candidate_origin,
        evidence_origin,
        custody: forge.custody,
        route_door,
        authority_effect: None,
    }
}
