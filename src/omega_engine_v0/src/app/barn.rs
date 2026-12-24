//! Stage 1: The Barn.
//!
//! Only a typed prompt slip crosses the parabolic wooden bridge. Admission
//! validates the bridge/slat, the `RoundState`, the `StageGraph` (no model on
//! host stages), and the `Roster` preset before handing off to Stage 2.

use std::fmt;

use crate::domain::roster::{Roster, RosterRefusal};
use crate::domain::stage_graph::{topo_order, Stage, StageGraphRefusal};
use crate::domain::state::{state_identity, DomainRefusal, RoundState};
use crate::domain::status::{ExecutionOrigin, ResearchStatus};
use crate::white_barn::{
    Arrival, Bridge, Crossing, Load, Refusal as SiteRefusal, TOWER_LIVES_HERE,
};
use crate::VerifiedGenerator;

#[derive(Clone, Debug)]
pub struct BarnEnvelope {
    pub arrival: Arrival,
    pub execution_origin: ExecutionOrigin,
    pub state: RoundState,
    pub stages: Vec<Stage>,
    pub roster: Roster,
    pub preset_name: String,
    pub prior_generator: Option<VerifiedGenerator>,
}

#[derive(Clone, Debug)]
pub struct AdmittedSlip {
    pub crossing: Crossing,
    pub slip_text: String,
    pub envelope_sha256: String,
    pub state_identity: String,
    pub ordered_stage_ids: Vec<String>,
    pub execution_origin: ExecutionOrigin,
    pub research_status: ResearchStatus,
    pub authority_effect: Option<()>,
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
    let _preset = envelope
        .roster
        .preset(&envelope.preset_name)
        .map_err(BarnRefusal::Roster)?;

    let ordered_stage_ids: Vec<String> = ordered.into_iter().map(|s| s.id).collect();
    let envelope_sha256 = crate::sha256_hex(
        format!(
            "state={state_id}|preset={}|origin={:?}|slip={slip_text}",
            envelope.preset_name, envelope.execution_origin
        )
        .as_bytes(),
    );

    Ok(AdmittedSlip {
        crossing,
        slip_text,
        envelope_sha256,
        state_identity: state_id,
        ordered_stage_ids,
        execution_origin: envelope.execution_origin,
        research_status: ResearchStatus::NotEstablished,
        authority_effect: None,
    })
}
