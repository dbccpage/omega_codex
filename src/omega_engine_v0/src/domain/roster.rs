//! Model roster, seat presets, and routing policy.
//!
//! Ported from `experiments/nvidia/omega_engine/roster.py`; the Python
//! module remains the owner for the Python shell during migration, this
//! module for `_v0` consumers. Retirement of the duplicate is owed when
//! the shell thins; no single-owner claim is made.
//! Enforces: family separation (`begemot.family != the_master.family`),
//! `short_seats_only` blocked on long seats, `unavailable` refused, ambiguous bare
//! IDs refused, and paid models refused pre-invocation without `allow_paid`.
//! No API keys are ever read or stored here. Family inequality is a
//! declared-configuration distinction only: it does not establish
//! model independence or independent evidence sources.

use std::collections::BTreeMap;
use std::fmt;

/// Employee seats that produce long work; short-seat-only models are
/// refused there. Seats are employees, not generic roles.
pub const LONG_SEATS: [&str; 3] = ["begemot", "koroviev", "the_master"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostClass {
    Free,
    Metered,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Availability {
    Available,
    Unavailable,
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RosterEntry {
    pub id: String,
    pub provider: String,
    pub cost_class: CostClass,
    pub family: String,
    pub max_output_tokens: Option<u32>,
    pub short_seats_only: bool,
    pub cost_units: u64,
    pub availability: Availability,
}

impl RosterEntry {
    pub fn key(&self) -> String {
        format!("{}:{}", self.provider, self.id)
    }

    pub fn is_paid(&self) -> bool {
        self.cost_class != CostClass::Free
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RosterRefusal {
    RosterEmpty,
    EmptyField(&'static str),
    DuplicateRosterEntry(String),
    CostUnits(String),
    RangeError(&'static str),
    UnknownModel(String),
    AmbiguousModel { id: String, providers: Vec<String> },
    UnknownPreset(String),
    ModelUnavailable(String),
    ShortSeatOnly { model: String, seat: String },
    SameFamily(String),
    PaidRefused(String),
}

impl RosterRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            RosterRefusal::RosterEmpty => "ROSTER_EMPTY",
            RosterRefusal::EmptyField(_) => "EMPTY_FIELD",
            RosterRefusal::DuplicateRosterEntry(_) => "DUPLICATE_ROSTER_ENTRY",
            RosterRefusal::CostUnits(_) => "COST_UNITS",
            RosterRefusal::RangeError(_) => "RANGE_ERROR",
            RosterRefusal::UnknownModel(_) => "UNKNOWN_MODEL",
            RosterRefusal::AmbiguousModel { .. } => "AMBIGUOUS_MODEL",
            RosterRefusal::UnknownPreset(_) => "UNKNOWN_PRESET",
            RosterRefusal::ModelUnavailable(_) => "MODEL_UNAVAILABLE",
            RosterRefusal::ShortSeatOnly { .. } => "SHORT_SEAT_ONLY",
            RosterRefusal::SameFamily(_) => "SAME_FAMILY",
            RosterRefusal::PaidRefused(_) => "PROVIDER_PAID_REFUSED",
        }
    }
}

impl fmt::Display for RosterRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Roster {
    entries: Vec<RosterEntry>,
    by_key: BTreeMap<String, usize>,
    presets: BTreeMap<String, BTreeMap<String, String>>,
}

impl Roster {
    pub fn try_new(
        entries: Vec<RosterEntry>,
        presets: BTreeMap<String, BTreeMap<String, String>>,
    ) -> Result<Self, RosterRefusal> {
        if entries.is_empty() {
            return Err(RosterRefusal::RosterEmpty);
        }
        let mut by_key = BTreeMap::new();
        for (idx, e) in entries.iter().enumerate() {
            // Canonical identifiers: nonempty, no surrounding
            // whitespace; provider must not contain ':' because the
            // routing key is `provider:id` and a colon in the provider
            // would make keys ambiguous.
            if e.id.trim().is_empty() || e.id.trim() != e.id {
                return Err(RosterRefusal::EmptyField("model.id"));
            }
            if e.provider.trim().is_empty()
                || e.provider.trim() != e.provider
                || e.provider.contains(':')
            {
                return Err(RosterRefusal::EmptyField("model.provider"));
            }
            if e.family.trim().is_empty() || e.family.trim() != e.family {
                return Err(RosterRefusal::EmptyField("model.family"));
            }
            if e.max_output_tokens == Some(0) {
                return Err(RosterRefusal::RangeError("max_output_tokens"));
            }
            if !e.is_paid() && e.cost_units != 0 {
                return Err(RosterRefusal::CostUnits(e.key()));
            }
            let key = e.key();
            if by_key.insert(key.clone(), idx).is_some() {
                return Err(RosterRefusal::DuplicateRosterEntry(key));
            }
        }
        for (pname, seats) in &presets {
            if pname.trim().is_empty() || pname.trim() != pname || seats.is_empty() {
                return Err(RosterRefusal::EmptyField("preset"));
            }
            for (seat, model_ref) in seats {
                if seat.trim().is_empty()
                    || seat.trim() != seat
                    || model_ref.trim().is_empty()
                    || model_ref.trim() != model_ref
                {
                    return Err(RosterRefusal::EmptyField("preset.seat"));
                }
            }
        }
        let roster = Self {
            entries,
            by_key,
            presets,
        };
        for name in roster.presets.keys() {
            roster.preset(name)?;
        }
        Ok(roster)
    }

    pub fn entries(&self) -> &[RosterEntry] {
        &self.entries
    }

    /// All presets (name -> seat -> model reference), for envelope
    /// fingerprinting and ownership inventory. Read-only.
    pub fn presets(&self) -> &BTreeMap<String, BTreeMap<String, String>> {
        &self.presets
    }

    pub fn resolve(&self, model_ref: &str) -> Result<&RosterEntry, RosterRefusal> {
        if model_ref.trim().is_empty() {
            return Err(RosterRefusal::EmptyField("model_ref"));
        }
        if let Some(&idx) = self.by_key.get(model_ref) {
            return Ok(&self.entries[idx]);
        }
        let hits: Vec<&RosterEntry> = self.entries.iter().filter(|e| e.id == model_ref).collect();
        match hits.as_slice() {
            [only] => Ok(*only),
            [] => Err(RosterRefusal::UnknownModel(model_ref.to_string())),
            many => Err(RosterRefusal::AmbiguousModel {
                id: model_ref.to_string(),
                providers: many.iter().map(|e| e.provider.clone()).collect(),
            }),
        }
    }

    pub fn preset(&self, name: &str) -> Result<BTreeMap<String, &RosterEntry>, RosterRefusal> {
        let Some(raw_seats) = self.presets.get(name) else {
            return Err(RosterRefusal::UnknownPreset(name.to_string()));
        };
        let mut resolved = BTreeMap::new();
        for (seat, model_ref) in raw_seats {
            let entry = self.resolve(model_ref)?;
            if entry.availability == Availability::Unavailable {
                return Err(RosterRefusal::ModelUnavailable(entry.key()));
            }
            if entry.short_seats_only && LONG_SEATS.contains(&seat.as_str()) {
                return Err(RosterRefusal::ShortSeatOnly {
                    model: entry.key(),
                    seat: seat.clone(),
                });
            }
            resolved.insert(seat.clone(), entry);
        }
        if let (Some(ctor), Some(cons)) = (resolved.get("begemot"), resolved.get("the_master")) {
            // Family separation is case-insensitive: "Google" and
            // "google" are the same family for this rule.
            if ctor.family.eq_ignore_ascii_case(&cons.family) {
                return Err(RosterRefusal::SameFamily(ctor.family.clone()));
            }
        }
        Ok(resolved)
    }

    fn eligible_for(&self, entry: &RosterEntry, seat: &str, allow_paid: bool) -> bool {
        if entry.availability == Availability::Unavailable {
            return false;
        }
        if entry.short_seats_only && LONG_SEATS.contains(&seat) {
            return false;
        }
        if entry.is_paid() && !allow_paid {
            return false;
        }
        true
    }

    /// Ordered primary + eligible fallback candidates for a seat.
    /// Refuses unavailable, short-seat-violating, or unauthorized paid primaries pre-call.
    pub fn fallback_order(
        &self,
        seat: &str,
        primary_ref: &str,
        allow_paid: bool,
    ) -> Result<Vec<&RosterEntry>, RosterRefusal> {
        if seat.trim().is_empty() {
            return Err(RosterRefusal::EmptyField("seat"));
        }
        let primary = self.resolve(primary_ref)?;
        if primary.availability == Availability::Unavailable {
            return Err(RosterRefusal::ModelUnavailable(primary.key()));
        }
        if primary.short_seats_only && LONG_SEATS.contains(&seat) {
            return Err(RosterRefusal::ShortSeatOnly {
                model: primary.key(),
                seat: seat.to_string(),
            });
        }
        if primary.is_paid() && !allow_paid {
            return Err(RosterRefusal::PaidRefused(primary.key()));
        }
        let primary_key = primary.key();
        let mut order = vec![primary];
        for entry in &self.entries {
            if entry.key() != primary_key && self.eligible_for(entry, seat, allow_paid) {
                order.push(entry);
            }
        }
        Ok(order)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(id: &str, provider: &str, family: &str) -> RosterEntry {
        RosterEntry {
            id: id.into(),
            provider: provider.into(),
            cost_class: CostClass::Free,
            family: family.into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        }
    }

    fn presets(pairs: &[(&str, &str)]) -> BTreeMap<String, BTreeMap<String, String>> {
        let seats: BTreeMap<String, String> = pairs
            .iter()
            .map(|(s, m)| (s.to_string(), m.to_string()))
            .collect();
        BTreeMap::from([("default".to_string(), seats)])
    }

    #[test]
    fn family_separation_is_case_insensitive() {
        let err = Roster::try_new(
            vec![entry("a", "p", "Google"), entry("b", "p", "google")],
            presets(&[("begemot", "p:a"), ("the_master", "p:b")]),
        )
        .unwrap_err();
        assert_eq!(err.code(), "SAME_FAMILY");
    }

    #[test]
    fn colon_in_provider_and_padded_ids_refused() {
        // provider "a:b" + id "c" would alias provider "a" + id "b:c".
        let err = Roster::try_new(vec![entry("c", "a:b", "f")], BTreeMap::new()).unwrap_err();
        assert_eq!(err.code(), "EMPTY_FIELD");
        let err = Roster::try_new(vec![entry(" c", "a", "f")], BTreeMap::new()).unwrap_err();
        assert_eq!(err.code(), "EMPTY_FIELD");
    }

    #[test]
    fn preset_validation_runs_at_construction() {
        // Unavailable model in a preset refuses the whole roster.
        let mut e = entry("a", "p", "f");
        e.availability = Availability::Unavailable;
        let err = Roster::try_new(vec![e], presets(&[("begemot", "p:a")])).unwrap_err();
        assert_eq!(err.code(), "MODEL_UNAVAILABLE");
        // Unknown model in a preset likewise.
        let err = Roster::try_new(
            vec![entry("a", "p", "f")],
            presets(&[("begemot", "p:ghost")]),
        )
        .unwrap_err();
        assert_eq!(err.code(), "UNKNOWN_MODEL");
    }
}
