//! Chapter 15: observer report simulation, obs2(adapter(x)) = decoder(obs1(x)).
//!
//! Port of `ch15_authority_isolation.py` (reconstructed from the Python).
//!
//! Dropped: `verify_authority_isolation` wrapped a value in `Accepted` and checked its
//! constant `authority_effect`. Here [`crate::wdp::core_types::AuthorityEffect`] has a
//! single variant, so the check has no content.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, Outcome, Value};

/// Checks the commuting square on every state of `obs1`; refuses a missing entry.
pub fn observer_report_simulation(
    obs1: &BTreeMap<i64, String>,
    obs2: &BTreeMap<i64, String>,
    adapter: &BTreeMap<i64, i64>,
    decoder: &BTreeMap<String, String>,
) -> Outcome<bool> {
    for (x, r1) in obs1 {
        let ax = adapter
            .get(x)
            .ok_or_else(|| invalid(format!("Adapter has no image for state {x}")))?;
        let direct = obs2
            .get(ax)
            .ok_or_else(|| invalid(format!("obs2 has no report for state {ax}")))?;
        let decoded = decoder
            .get(r1)
            .ok_or_else(|| invalid(format!("Decoder has no image for report '{r1}'")))?;
        if direct != decoded {
            return Ok(false);
        }
    }
    Ok(true)
}

/// low/high on {0, 1} against 0V/5V on {10, 20}.
pub fn evaluate_ch15() -> Outcome<ChapterReport> {
    let s = |x: &str| x.to_owned();
    let obs1: BTreeMap<i64, String> = [(0, s("low")), (1, s("high"))].into_iter().collect();
    let obs2: BTreeMap<i64, String> = [(10, s("0V")), (20, s("5V"))].into_iter().collect();
    let adapter: BTreeMap<i64, i64> = [(0, 10), (1, 20)].into_iter().collect();
    let decoder: BTreeMap<String, String> =
        [(s("low"), s("0V")), (s("high"), s("5V"))].into_iter().collect();
    let sim = observer_report_simulation(&obs1, &obs2, &adapter, &decoder)?;
    if !sim {
        return Err(mismatch("Observer simulation commuting diagram failed"));
    }
    Ok(report([
        ("chapter", Value::from(15i64)),
        ("observer_simulation_verified", Value::from(sim)),
    ]))
}
