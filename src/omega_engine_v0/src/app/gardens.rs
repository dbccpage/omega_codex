//! Stage 5: The Gardens (`LeftConsolidate` vs `RightReplace`).
//!
//! Replaces the legacy constant stub `white_barn::garden` (`{ left_open: true,
//! right_open: true }`). Enforces custody-checked state progression:
//! - `LeftConsolidate`: advances `round_id`, preserves prior operons/dead_ends/
//!   antibodies, merges any newly captured antibodies from Stage 6, and checks
//!   `domain::state::validate_consolidation`.
//! - `RightReplace`: advances `round_id`, records sanctuary aging (2-round
//!   protection window for new alien/experimental entries via
//!   `domain::state::apply_antibodies`), and never weakens the crucible target.
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::fmt;

use crate::app::sieve::{GardenDoor, SieveVerdict};
use crate::domain::antibody::AntibodyLedger;
use crate::domain::state::{
    apply_antibodies, state_identity, validate_consolidation, AntibodyRule, DomainRefusal,
    RoundState, SanctuaryEntry, SanctuaryStatus,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GardenRefusal {
    ConsolidationRejected(DomainRefusal),
}

impl fmt::Display for GardenRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "GARDEN_REFUSAL: {self:?}")
    }
}

#[derive(Clone, Debug)]
pub struct GardenOutcome {
    pub door: GardenDoor,
    pub next_state: RoundState,
    pub state_out_sha256: String,
    pub sanctuary_protected: Vec<String>,
    pub active_antibodies_for_next: Vec<AntibodyRule>,
    pub authority_effect: Option<()>,
}

/// Pure host state transition for Stage 5. Merges newly active antibodies
/// (capped to `antibody_cap`) without silently dropping or redefining prior
/// state custody records.
pub fn enter_garden(
    prev: &RoundState,
    sieve: &SieveVerdict,
    ledger: &AntibodyLedger,
    antibody_cap: usize,
    new_sanctuary_entry: Option<SanctuaryEntry>,
) -> Result<GardenOutcome, GardenRefusal> {
    let mut next = prev.clone();
    next.round_id = prev.round_id.saturating_add(1);

    let next_round_id = next.round_id;
    let mut existing_ids: Vec<String> = next.antibodies.iter().map(|a| a.id.clone()).collect();
    for rule in ledger.active_capped(antibody_cap) {
        if !existing_ids.contains(&rule.id) && next.antibodies.len() < antibody_cap {
            existing_ids.push(rule.id.clone());
            next.antibodies.push(rule);
        }
    }

    if sieve.route_door == GardenDoor::RightReplace {
        if let Some(entry) = new_sanctuary_entry {
            if !next.sanctuary.iter().any(|s| s.idea_id == entry.idea_id) {
                next.sanctuary.push(entry);
            }
        }
    }

    // Check consolidation custody rules (monotone round_id, no dropped/redefined
    // operons/dead_ends/sanctuary, antibody cap, monotone budget).
    validate_consolidation(prev, &next, antibody_cap)
        .map_err(GardenRefusal::ConsolidationRejected)?;

    // Determine sanctuary protection for the next round using the 2-round rule.
    let active_rules: Vec<AntibodyRule> = next.antibodies.clone();
    let failing: BTreeSet<&str> = BTreeSet::new();
    let verdicts = apply_antibodies(&next.sanctuary, &failing, next_round_id)
        .map_err(GardenRefusal::ConsolidationRejected)?;
    let protected: Vec<String> = verdicts
        .into_iter()
        .filter(|v| v.status == SanctuaryStatus::Protected)
        .map(|v| v.idea_id)
        .collect();

    let state_out_sha256 =
        state_identity(&next).map_err(GardenRefusal::ConsolidationRejected)?;

    Ok(GardenOutcome {
        door: sieve.route_door,
        next_state: next,
        state_out_sha256,
        sanctuary_protected: protected,
        active_antibodies_for_next: active_rules,
        authority_effect: None,
    })
}
