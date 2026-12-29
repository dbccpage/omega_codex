//! Chapter 21: every admitted hypothesis names a provider.
//!
//! Port of `ch21_open_obligations.py` (reconstructed from the Python). The check
//! rejects empty names and an admission that names itself as provider. It does not
//! detect longer provider cycles and does not check that a provider exists. Python's
//! duplicate field `unpriced_inputs_empty` (always equal to `all_admissions_priced`)
//! is dropped.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::{report, ChapterReport};
use crate::wdp::core_types::{mismatch, Outcome, Value};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgePricing {
    pub admissions_count: usize,
    pub all_admissions_priced: bool,
}

pub fn verify_bridge_obligation_pricing(admissions: &BTreeMap<String, String>) -> BridgePricing {
    BridgePricing {
        admissions_count: admissions.len(),
        all_admissions_priced: admissions
            .iter()
            .all(|(a, p)| !a.is_empty() && !p.is_empty() && a != p),
    }
}

/// The five bridge admissions of the Python catalog.
pub fn evaluate_ch21() -> Outcome<ChapterReport> {
    let catalog: BTreeMap<String, String> = [
        ("GEN_WDP_O01_CARRIER_CUT", "TFQ-0566"),
        ("GEN_WDP_O02_OBSERVER_REPAIR", "TFQ-0567"),
        ("GEN_WDP_O03_GUARDED_HISTORY", "TFQ-0568"),
        ("GEN_WDP_O04_REDUCTION_SCALE", "TFQ-0569"),
        ("GEN_WDP_O05_AUTH_FIREWALL", "TFQ-0570"),
    ]
    .iter()
    .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
    .collect();
    let p = verify_bridge_obligation_pricing(&catalog);
    if !p.all_admissions_priced {
        return Err(mismatch("Bridge admissions failed pricing verification"));
    }
    Ok(report([
        ("chapter", Value::from(21i64)),
        ("bridge_obligations_registered", Value::from(p.admissions_count)),
        ("all_admissions_priced", Value::from(true)),
    ]))
}
