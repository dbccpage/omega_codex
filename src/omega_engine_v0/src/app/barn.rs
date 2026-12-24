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
//! (including `None` vs `Some("")`) changes the encoding; the hash is
//! an index over that encoding, not mathematical identity. The slip also carries the admitted preset's
//! seat->model map so Stage 3 execution seats can be checked against the
//! admitted configuration (R05).

use std::collections::BTreeMap;
use std::fmt;

use crate::domain::roster::{Availability, CostClass, Roster, RosterRefusal};
use crate::domain::stage_graph::{topo_order, Executor, Stage, StageGraphRefusal};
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

fn push_opt_str(buf: &mut Vec<u8>, value: &Option<String>) {
    // R20: discriminant preserved; None != Some("").
    match value {
        None => buf.push(0),
        Some(s) => {
            buf.push(1);
            push_str(buf, s);
        }
    }
}

/// Complete envelope identity (R02, R20): explicit versioned encoding
/// (`barn-envelope-v3`) of every field of `BarnEnvelope` — length-prefixed
/// strings, discriminant bytes for options/enums, fixed-width integers,
/// no `Debug` formatting. The encoding is injective over its input
/// types up to the stated equivalence (identical admitted records encode
/// identically; any field substitution, including `None` vs `Some("")`,
/// changes the encoding). The SHA-256 hash is an index/binding over this
/// encoding subject to collision assumptions, not mathematical identity.
/// Note: `prior_generator.operation.solve` is a function pointer and is
/// identified by its declared method/applicability pair, matching
/// `StackedOperation`'s own equality contract.
fn envelope_fingerprint(envelope: &BarnEnvelope, slip_text: &str, state_id: &str) -> String {
    let mut buf = Vec::new();
    push_str(&mut buf, "barn-envelope-v3");
    push_str(&mut buf, slip_text);
    buf.push(match envelope.candidate_origin {
        ExecutionOrigin::Synthetic => 0,
        ExecutionOrigin::Live => 1,
        ExecutionOrigin::Host => 2,
    });
    push_str(&mut buf, state_id);
    buf.extend_from_slice(&(envelope.stages.len() as u64).to_be_bytes());
    for stage in &envelope.stages {
        push_str(&mut buf, &stage.id);
        push_str(&mut buf, &stage.name);
        buf.push(match stage.executor {
            Executor::Model => 0,
            Executor::Host => 1,
        });
        buf.extend_from_slice(&(stage.requires.len() as u64).to_be_bytes());
        for req in &stage.requires {
            push_str(&mut buf, req);
        }
        push_opt_str(&mut buf, &stage.seat);
        push_opt_str(&mut buf, &stage.model);
        push_opt_str(&mut buf, &stage.handler);
    }
    buf.extend_from_slice(&(envelope.roster.entries().len() as u64).to_be_bytes());
    for entry in envelope.roster.entries() {
        push_str(&mut buf, &entry.id);
        push_str(&mut buf, &entry.provider);
        buf.push(match entry.cost_class {
            CostClass::Free => 0,
            CostClass::Metered => 1,
        });
        push_str(&mut buf, &entry.family);
        match entry.max_output_tokens {
            None => buf.push(0),
            Some(n) => {
                buf.push(1);
                buf.extend_from_slice(&n.to_be_bytes());
            }
        }
        buf.push(entry.short_seats_only as u8);
        buf.extend_from_slice(&entry.cost_units.to_be_bytes());
        buf.push(match entry.availability {
            Availability::Available => 0,
            Availability::Unavailable => 1,
            Availability::Unknown => 2,
        });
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
            push_str(&mut buf, gen.operation.method);
            push_str(&mut buf, gen.operation.applicability);
            buf.extend_from_slice(&(gen.certificates.len() as u64).to_be_bytes());
            for cert in &gen.certificates {
                for part in [
                    &cert.solution,
                    &cert.target,
                    &cert.evaluated,
                    &cert.protected_image,
                ] {
                    buf.extend_from_slice(&(part.len() as u64).to_be_bytes());
                    buf.extend_from_slice(part);
                }
                buf.push(cert.target_met as u8);
                buf.push(cert.protected_clear as u8);
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::roster::RosterEntry;
    use crate::domain::stage_graph::default_white_barn_graph;
    use crate::domain::state::{Budget, Portfolio};

    fn envelope() -> BarnEnvelope {
        let entries = vec![RosterEntry {
            id: "m".into(),
            provider: "p".into(),
            cost_class: CostClass::Free,
            family: "f".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        }];
        let mut seats = BTreeMap::new();
        seats.insert("constructor".into(), "p:m".into());
        let mut presets = BTreeMap::new();
        presets.insert("default".into(), seats);
        BarnEnvelope {
            arrival: Arrival::Slip("slip".into()),
            candidate_origin: ExecutionOrigin::Synthetic,
            state: RoundState {
                round_id: 1,
                prompt: "q".into(),
                operons: vec![],
                dead_ends: vec![],
                antibodies: vec![],
                portfolio: Portfolio::default(),
                budget: Budget::default(),
                mutagens: vec![],
                sanctuary: vec![],
                stage_antibodies: BTreeMap::new(),
            },
            stages: default_white_barn_graph(),
            roster: Roster::try_new(entries, presets).unwrap(),
            preset_name: "default".into(),
            prior_generator: None,
        }
    }

    #[test]
    fn fingerprint_encoding_injective_mutations() {
        // R20 mutation table over the encoding itself.
        let base = envelope();
        let fp = |e: &BarnEnvelope| envelope_fingerprint(e, "slip", "state-id");
        assert_eq!(fp(&base), fp(&envelope()));
        // None vs Some("") on an optional stage field.
        let mut e = envelope();
        let idx = e.stages.iter().position(|s| s.model.is_none()).unwrap();
        e.stages[idx].model = Some(String::new());
        assert_ne!(fp(&base), fp(&e));
        // Executor change.
        let mut e = envelope();
        e.stages[0].executor = Executor::Model;
        assert_ne!(fp(&base), fp(&e));
        // Field-boundary shift: id/name concatenation ambiguity.
        let mut e = envelope();
        e.stages[0].name = format!("{}{}", e.stages[0].id, e.stages[0].name);
        e.stages[0].id = String::new();
        assert_ne!(fp(&base), fp(&e));
        // Roster configuration change.
        let mut e = envelope();
        e.preset_name = "other".into();
        assert_ne!(fp(&base), fp(&e));
        // Candidate origin change.
        let mut e = envelope();
        e.candidate_origin = ExecutionOrigin::Live;
        assert_ne!(fp(&base), fp(&e));
    }
}
