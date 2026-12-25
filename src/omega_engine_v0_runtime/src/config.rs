//! Config loader for `roster.conf` and versioned markdown templates.
//!
//! Zero external crates. Validates every roster entry through `_v0::domain::Roster::try_new`.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use _v0::domain::roster::{Availability, CostClass, Roster, RosterEntry};
use _v0::domain::template::{OutputContract, SeatRole, TemplateSpec};

#[derive(Clone, Debug)]
pub struct ModelMeta {
    pub slug: String,
    pub endpoint: String,
    pub provider: String,
    pub cost_class: CostClass,
    pub max_output_tokens: u64,
}

#[derive(Clone, Debug)]
pub struct LoadedRoster {
    pub roster: Roster,
    pub meta_by_key: BTreeMap<String, ModelMeta>,
}

pub fn load_roster(path: &Path) -> Result<LoadedRoster, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read roster {}: {e}", path.display()))?;
    let mut entries = Vec::new();
    let mut meta_by_key = BTreeMap::new();
    let mut presets: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();

    for (lineno, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('|').map(|s| s.trim()).collect();
        if cols[0] == "preset" {
            if cols.len() != 4 {
                return Err(format!("line {}: expected 4 columns for preset", lineno + 1));
            }
            presets
                .entry(cols[1].to_string())
                .or_default()
                .insert(cols[2].to_string(), cols[3].to_string());
            continue;
        }
        if cols.len() != 8 && cols.len() != 9 {
            return Err(format!(
                "line {}: expected 8 or 9 pipe-separated columns for model entry",
                lineno + 1
            ));
        }
        let cost_class = match cols[4] {
            "free" => CostClass::Free,
            "metered" => CostClass::Metered,
            other => return Err(format!("line {}: invalid cost_class {other:?}", lineno + 1)),
        };
        let cost_units: u64 = cols[5]
            .parse()
            .map_err(|_| format!("line {}: invalid cost_units {:?}", lineno + 1, cols[5]))?;
        let short_only: bool = cols[6]
            .parse()
            .map_err(|_| format!("line {}: invalid short_only {:?}", lineno + 1, cols[6]))?;
        let max_output_tokens: u64 = if cols.len() == 9 {
            cols[8]
                .parse()
                .map_err(|_| format!("line {}: invalid max_output_tokens {:?}", lineno + 1, cols[8]))?
        } else {
            32768
        };
        let entry = RosterEntry {
            id: cols[0].to_string(),
            provider: cols[1].to_string(),
            cost_class,
            family: cols[3].to_string(),
            max_output_tokens: Some(max_output_tokens.min(u32::MAX as u64) as u32),
            short_seats_only: short_only,
            cost_units,
            availability: Availability::Available,
        };
        let key = entry.key();
        meta_by_key.insert(
            key,
            ModelMeta {
                slug: cols[2].to_string(),
                endpoint: cols[7].to_string(),
                provider: cols[1].to_string(),
                cost_class,
                max_output_tokens,
            },
        );
        entries.push(entry);
    }

    let roster = Roster::try_new(entries, presets).map_err(|e| format!("roster invalid: {e}"))?;
    Ok(LoadedRoster {
        roster,
        meta_by_key,
    })
}

pub fn load_template(
    path: &Path,
    id: &str,
    seat_role: SeatRole,
    stage_id: &str,
    permits_antibodies: bool,
    inputs: &[&str],
    contract: OutputContract,
) -> Result<TemplateSpec, String> {
    let body = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read template {}: {e}", path.display()))?;
    let declared: BTreeSet<String> = inputs.iter().map(|s| s.to_string()).collect();
    let refusals = BTreeSet::from(["REFUSE_INSUFFICIENT_TERMS".to_string()]);
    TemplateSpec::try_new(
        id,
        1,
        seat_role,
        stage_id,
        permits_antibodies,
        declared,
        contract,
        refusals,
        body,
    )
    .map_err(|e| format!("template {id} invalid: {e}"))
}
