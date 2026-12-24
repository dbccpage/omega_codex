//! Stage 1: The Barn.
//!
//! Only a typed prompt slip crosses the parabolic wooden bridge. Admission
//! validates the bridge/slat, the `RoundState`, the `StageGraph` (no model on
//! host stages), and the `Roster` preset before handing off to Stage 2.
//!
//! Chain of custody (R01-R03, R08): `AdmittedSlip` has private fields and
//! is constructible only by [`admit_envelope`]. Its `envelope_sha256` is a
//! complete, length-prefixed encoding of the whole envelope (arrival slip,
//! candidate origin, state identity, every stage field, every roster entry
//! and preset, preset name, prior generator) — substituting any field
//! changes the fingerprint. The slip also carries the admitted preset's
//! seat->model map so Stage 3 execution seats can be checked against the
//! admitted configuration (R05).

use std::collections::BTreeMap;
use std::fmt;

use crate::domain::roster::{Roster, RosterRefusal};
use crate::domain::stage_graph::{topo_order, Stage, StageGraphRefusal};
use crate::domain::state::{state_identity, DomainRefusal, RoundState};
use crate::domain::status::{ExecutionOrigin, ResearchStatus};
use crate::white_barn::{
    Arrival, Bridge, Crossing, Load, Refusal as SiteRefusal, TOWER_LIVES_HERE,
};
use crate::VerifiedGenerator;

/// Raw admission input. Fields are public because this is an unvalidated
/// record; validation happens in [`admit_envelope`] and only the resulting
/// [`AdmittedSlip`] carries admission invariants.
#[derive(Clone, Debug)]
pub struct BarnEnvelope {
    pub arrival: Arrival,
    /// Origin of candidate generation (R04): who/what will produce the
    /// candidate. Distinct from verification-evidence origin; a synthetic
    /// candidate checked by a real host checker is not a synthetic checker.
    pub candidate_origin: ExecutionOrigin,
    pub state: RoundState,
    pub stages: Vec<Stage>,
    pub roster: Roster,
    pub preset_name: String,
    pub prior_generator: Option<VerifiedGenerator>,
}

/// Validated admission record. Private fields: the only constructor is
/// [`admit_envelope`], so holding an `AdmittedSlip` establishes that the
/// envelope it fingerprints passed admission at that moment. It does not
/// establish that any later-supplied state/roster/seats match it; each
/// downstream stage rechecks identity against this slip.
#[derive(Clone, Debug)]
pub struct AdmittedSlip {
    crossing: Crossing,
    slip_text: String,
    envelope_sha256: String,
    state_identity: String,
    ordered_stage_ids: Vec<String>,
    admitted_seats: BTreeMap<String, String>,
    candidate_origin: ExecutionOrigin,
    research_status: ResearchStatus,
    authority_effect: Option<()>,
}

impl AdmittedSlip {
    pub fn crossing(&self) -> &Crossing {
        &self.crossing
    }
    pub fn slip_text(&self) -> &str {
        &self.slip_text
    }
    pub fn envelope_sha256(&self) -> &str {
        &self.envelope_sha256
    }
    pub fn state_identity(&self) -> &str {
        &self.state_identity
    }
    pub fn ordered_stage_ids(&self) -> &[String] {
        &self.ordered_stage_ids
    }
    /// Admitted preset seat name -> roster model key (`provider:id`).
    pub fn admitted_seats(&self) -> &BTreeMap<String, String> {
        &self.admitted_seats
    }
    pub fn candidate_origin(&self) -> ExecutionOrigin {
        self.candidate_origin
    }
    pub fn research_status(&self) -> ResearchStatus {
        self.research_status
    }
    pub fn authority_effect(&self) -> Option<()> {
        self.authority_effect
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BarnRefusal {
    TowerMissing,
    Site(SiteRefusal),
    State(DomainRefusal),
    StageGraph(StageGraphRefusal),
    Roster(RosterRefusal),
}

impl fmt::Display for BarnRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

fn push_field(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
    buf.extend_from_slice(bytes);
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    push_field(buf, s.as_bytes());
}

/// Complete envelope identity (R02): every field of `BarnEnvelope` enters
/// the length-prefixed encoding, so no two distinct envelopes share a
/// fingerprint by omission. The hash is an index/binding, not proof.
fn envelope_fingerprint(envelope: &BarnEnvelope, slip_text: &str, state_id: &str) -> String {
    let mut buf = Vec::new();
    push_str(&mut buf, "barn-envelope-v2");
    push_str(&mut buf, slip_text);
    push_str(&mut buf, &format!("{:?}", envelope.candidate_origin));
    push_str(&mut buf, state_id);
    buf.extend_from_slice(&(envelope.stages.len() as u64).to_be_bytes());
    for stage in &envelope.stages {
        push_str(&mut buf, &stage.id);
        push_str(&mut buf, &stage.name);
        push_str(&mut buf, &format!("{:?}", stage.executor));
        buf.extend_from_slice(&(stage.requires.len() as u64).to_be_bytes());
        for req in &stage.requires {
            push_str(&mut buf, req);
        }
        push_str(&mut buf, stage.seat.as_deref().unwrap_or(""));
        push_str(&mut buf, stage.model.as_deref().unwrap_or(""));
        push_str(&mut buf, stage.handler.as_deref().unwrap_or(""));
    }
    buf.extend_from_slice(&(envelope.roster.entries().len() as u64).to_be_bytes());
    for entry in envelope.roster.entries() {
        push_str(&mut buf, &entry.key());
        push_str(&mut buf, &format!("{:?}", entry.cost_class));
        push_str(&mut buf, &entry.family);
        push_str(&mut buf, &format!("{:?}", entry.max_output_tokens));
        push_str(&mut buf, &format!("{}", entry.short_seats_only));
        buf.extend_from_slice(&entry.cost_units.to_be_bytes());
        push_str(&mut buf, &format!("{:?}", entry.availability));
    }
    buf.extend_from_slice(&(envelope.roster.presets().len() as u64).to_be_bytes());
    for (name, seats) in envelope.roster.presets() {
        push_str(&mut buf, name);
        buf.extend_from_slice(&(seats.len() as u64).to_be_bytes());
        for (seat, model_ref) in seats {
            push_str(&mut buf, seat);
            push_str(&mut buf, model_ref);
        }
    }
    push_str(&mut buf, &envelope.preset_name);
    match &envelope.prior_generator {
        None => buf.push(0),
        Some(gen) => {
            buf.push(1);
            push_str(&mut buf, gen.method);
            push_str(&mut buf, gen.applicability);
            push_str(&mut buf, &format!("{:?}", gen.operation));
            push_str(&mut buf, &format!("{:?}", gen.certificates));
        }
    }
    crate::sha256_hex(&buf)
}

/// Stage 1 admission: fail closed on any site, state, graph, or roster defect.
pub fn admit_envelope(envelope: &BarnEnvelope) -> Result<AdmittedSlip, BarnRefusal> {
    if !TOWER_LIVES_HERE {
        return Err(BarnRefusal::TowerMissing);
    }
    let (crossing, slip_text) = match &envelope.arrival {
        Arrival::FromWater => return Err(BarnRefusal::Site(SiteRefusal::NotTheBridge)),
        Arrival::Person => {
            return match Bridge::cross(Load::person()) {
                Err(r) => Err(BarnRefusal::Site(r)),
                Ok(_) => Err(BarnRefusal::Site(SiteRefusal::PersonNotAdmitted)),
            };
        }
        Arrival::Slip(text) => {
            let crossing = Bridge::cross(Load::slip()).map_err(BarnRefusal::Site)?;
            if text.trim().is_empty() {
                return Err(BarnRefusal::Site(SiteRefusal::EmptySlat));
            }
            (crossing, text.clone())
        }
    };

    let state_id = state_identity(&envelope.state).map_err(BarnRefusal::State)?;
    let ordered = topo_order(&envelope.stages).map_err(BarnRefusal::StageGraph)?;
    let preset = envelope
        .roster
        .preset(&envelope.preset_name)
        .map_err(BarnRefusal::Roster)?;
    let admitted_seats: BTreeMap<String, String> = preset
        .into_iter()
        .map(|(seat, entry)| (seat, entry.key()))
        .collect();

    let ordered_stage_ids: Vec<String> = ordered.into_iter().map(|s| s.id).collect();
    let envelope_sha256 = envelope_fingerprint(envelope, &slip_text, &state_id);

    Ok(AdmittedSlip {
        crossing,
        slip_text,
        envelope_sha256,
        state_identity: state_id,
        ordered_stage_ids,
        admitted_seats,
        candidate_origin: envelope.candidate_origin,
        research_status: ResearchStatus::NotEstablished,
        authority_effect: None,
    })
}
