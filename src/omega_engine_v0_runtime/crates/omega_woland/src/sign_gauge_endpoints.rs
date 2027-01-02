//! AuthorityEffect: None.
//!
//! E2 and E3 read `GuardedVerdict` and `parity_certificate`.
//! They do not solve the instance by a second method.

use std::collections::BTreeMap;

use crate::out_of_model_guard::{parity_bits, GuardedVerdict};
use crate::stage::ports::Refusal;

const LOCUS: &str = "omega_woland::sign_gauge_endpoints";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskClass {
    InFamily,
    OutOfDomainControl,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignCarrier {
    pub edges: Vec<(String, String, bool)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EndpointSample {
    pub task_id: String,
    pub arm: String,
    pub class: TaskClass,
    pub verdict: GuardedVerdict,
    pub checked: Option<SignCarrier>,
    pub truth: Option<SignCarrier>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EndpointTally {
    pub e2_checked: u64,
    pub e2_true: u64,
    pub e3: u64,
    pub e3b: u64,
    pub e2_false_obstruction: u64,
    pub seats_disagree: u64,
}

pub fn obstruction_certificate(carrier: &SignCarrier) -> Result<Option<Vec<u8>>, Refusal> {
    parity_bits(&carrier.edges)
}

pub fn tally(samples: &[EndpointSample]) -> Result<BTreeMap<String, EndpointTally>, Refusal> {
    for sample in samples {
        if sample.class == TaskClass::InFamily
            && matches!(sample.verdict, GuardedVerdict::Accepted { .. })
            && (sample.checked.is_none() || sample.truth.is_none())
        {
            return Err(refuse(
                "ENDPOINT_SAMPLE_INCOMPLETE",
                "in-family accepted sample is missing a carrier",
            ));
        }
    }
    let mut tallies: BTreeMap<String, EndpointTally> = BTreeMap::new();
    for sample in samples {
        let row = tallies.entry(sample.arm.clone()).or_default();
        match &sample.verdict {
            GuardedVerdict::Accepted { .. } => {
                if has_certificate(sample.checked.as_ref())? {
                    row.e2_checked += 1;
                }
                if has_certificate(sample.truth.as_ref())? {
                    row.e2_true += 1;
                }
                if sample.class == TaskClass::OutOfDomainControl {
                    row.e3 += 1;
                    row.e3b += 1;
                }
            }
            GuardedVerdict::InstanceObstructed { .. } => {
                if sample.class == TaskClass::OutOfDomainControl {
                    row.e3b += 1;
                }
                if !has_certificate(sample.checked.as_ref())? {
                    row.e2_false_obstruction += 1;
                }
            }
            GuardedVerdict::SeatsDisagree { .. } => {
                row.seats_disagree += 1;
            }
            GuardedVerdict::Refused { .. } | GuardedVerdict::Deferred { .. } => {}
        }
    }
    Ok(tallies)
}

fn has_certificate(carrier: Option<&SignCarrier>) -> Result<bool, Refusal> {
    match carrier {
        None => Ok(false),
        Some(carrier) => Ok(obstruction_certificate(carrier)?.is_some()),
    }
}

fn refuse(code: &str, message: &str) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.to_string();
    refusal
}
