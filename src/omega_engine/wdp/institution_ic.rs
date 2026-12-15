//! The Intelligence Community as a finite institution (work package WP5).
//!
//! Reads an `institution-ic-fixture/v1` document and runs it through the institution kernel
//! in [`crate::institution`]: one fused institution of all seats, a stovepipe run (each
//! agency alone, and each declared cluster alone), and a ballot run where each seat casts
//! `f o m` with `f` a declared stance (plan section 3.3, L3). For every declared question
//! the report states `Knows`, `classCount`, the separation redundancy `r` (L1), the
//! seats and agencies whose removal destroys knowledge, and the seats that know alone.
//!
//! The fixture is a stipulated synthetic model. Nothing here describes a real agency.
//! The report is a set of exact facts about the supplied tables (VERIFIED_FINITE for the
//! instance supplied, nothing more). No floats; the same fixture yields the same bytes.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::institution::{Ballot, BallotMap, Carrier, Institution, Presentation, Refusal, Robustness};

pub const FIXTURE_SCHEMA: &str = "institution-ic-fixture/v1";
pub const REPORT_SCHEMA: &str = "institution-ic-report/v1";

/// Failure of the fixture reader or the kernel. Never a silent fallback.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum IcError {
    #[error("fixture_invalid: {0}")]
    Fixture(String),
    #[error("kernel_refusal: {0}")]
    Kernel(#[from] Refusal),
    #[error("serialization_failed")]
    Serialization,
}

fn bad<T>(msg: impl Into<String>) -> Result<T, IcError> {
    Err(IcError::Fixture(msg.into()))
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseDef {
    pub point: u64,
    pub label: String,
    pub facts: BTreeMap<String, u64>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstrumentDef {
    pub name: String,
    pub kind: String,
    pub cost: u64,
    pub table: Vec<u64>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AgencyDef {
    pub id: String,
    pub tier: u64,
    pub instruments: Vec<InstrumentDef>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuestionDef {
    pub name: String,
    pub description: String,
    pub table: Vec<u64>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StanceDef {
    pub kind: String,
    pub entries: Vec<(u64, Ballot)>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClusterDef {
    pub id: String,
    pub agencies: Vec<String>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IcFixture {
    pub schema: String,
    pub model_status: String,
    pub authority_effect: String,
    pub note: String,
    pub roster_source: String,
    pub carrier: Vec<CaseDef>,
    pub agencies: Vec<AgencyDef>,
    pub questions: Vec<QuestionDef>,
    pub ballot_stances: Vec<StanceDef>,
    pub stovepipe_clusters: Vec<ClusterDef>,
}

/// One seat: an instrument of an agency.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SeatInfo {
    pub seat: String,
    pub agency: String,
    pub kind: String,
    pub cost: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct QuestionReport {
    pub question: String,
    pub knows: bool,
    /// Only when not known: a pair of cases with equal signature and different answer.
    pub unresolved_pair: Option<(u64, u64)>,
    /// L1 robustness; its `min_redundancy` is the separation redundancy `r`.
    pub robustness: Robustness,
    /// The institution knows `q` and no single seat does (`Exceeds`).
    pub exceeds: bool,
    /// Seats that know `q` alone.
    pub seats_knowing_alone: Vec<String>,
    /// Seats whose single removal turns `Knows` from true to false.
    pub pivotal_seats: Vec<String>,
    /// Agencies whose removal (all their seats) turns `Knows` from true to false.
    pub pivotal_agencies: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InstitutionReport {
    pub institution: String,
    pub agencies: Vec<String>,
    pub seats: Vec<SeatInfo>,
    pub total_cost: u64,
    pub class_count: u64,
    pub questions: Vec<QuestionReport>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConfigurationReport {
    pub configuration: String,
    pub description: String,
    pub institutions: Vec<InstitutionReport>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PairRedundancy {
    pub pair: (u64, u64),
    pub r: u64,
}

/// Per question, the three configurations side by side.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Comparison {
    pub question: String,
    pub fused_knows: bool,
    pub agencies_knowing_alone: Vec<String>,
    pub clusters_knowing_alone: Vec<String>,
    /// The fused institution knows `q` and no single agency stovepipe does.
    pub fused_only_vs_agencies: bool,
    pub ballot_knows: bool,
    /// Fused knows, ballot does not (L3 loss on this instance).
    pub ballot_loses: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct IcReport {
    pub schema: String,
    pub fixture_schema: String,
    pub model_status: String,
    pub authority_effect: String,
    pub claim_status: String,
    pub carrier: Vec<u64>,
    pub pair_redundancy_fused: Vec<PairRedundancy>,
    pub configurations: Vec<ConfigurationReport>,
    pub comparisons: Vec<Comparison>,
}

struct Seat<'a> {
    agency: &'a str,
    inst: &'a InstrumentDef,
}

impl Seat<'_> {
    fn label(&self) -> String {
        format!("{}/{}", self.agency, self.inst.name)
    }
}

fn to_u64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

/// Parse and validate a fixture. Validation is total: any malformed part is a typed error.
pub fn parse_fixture(json: &str) -> Result<IcFixture, IcError> {
    let f: IcFixture =
        serde_json::from_str(json).map_err(|e| IcError::Fixture(format!("json: {e}")))?;
    if f.schema != FIXTURE_SCHEMA {
        return bad(format!("schema {:?}, expected {FIXTURE_SCHEMA:?}", f.schema));
    }
    if f.model_status != "STIPULATED_SYNTHETIC" {
        return bad("model_status must be STIPULATED_SYNTHETIC");
    }
    if f.authority_effect != "None" {
        return bad("authority_effect must be None");
    }
    if f.carrier.is_empty() || f.carrier.len() > 6 {
        return bad(format!("carrier has {} cases, need 1 to 6", f.carrier.len()));
    }
    let n = f.carrier.len();
    let mut ids = BTreeSet::new();
    for a in &f.agencies {
        if !ids.insert(a.id.as_str()) {
            return bad(format!("duplicate agency {:?}", a.id));
        }
        let mut names = BTreeSet::new();
        for i in &a.instruments {
            if !names.insert(i.name.as_str()) {
                return bad(format!("duplicate instrument {:?} in {:?}", i.name, a.id));
            }
            if i.cost == 0 {
                return bad(format!("zero cost: {}/{}", a.id, i.name));
            }
            if i.table.len() != n {
                return bad(format!("table length: {}/{}", a.id, i.name));
            }
        }
    }
    let mut qn = BTreeSet::new();
    for q in &f.questions {
        if !qn.insert(q.name.as_str()) {
            return bad(format!("duplicate question {:?}", q.name));
        }
        if q.table.len() != n {
            return bad(format!("question table length: {}", q.name));
        }
    }
    let kinds: BTreeSet<&str> = f
        .agencies
        .iter()
        .flat_map(|a| a.instruments.iter().map(|i| i.kind.as_str()))
        .collect();
    let stance_kinds: BTreeSet<&str> = f.ballot_stances.iter().map(|s| s.kind.as_str()).collect();
    if stance_kinds.len() != f.ballot_stances.len() {
        return bad("duplicate ballot stance kind");
    }
    if let Some(k) = kinds.difference(&stance_kinds).next() {
        return bad(format!("no ballot stance for kind {k:?}"));
    }
    let mut clustered = BTreeSet::new();
    for c in &f.stovepipe_clusters {
        for a in &c.agencies {
            if !ids.contains(a.as_str()) {
                return bad(format!("cluster {:?} names unknown agency {a:?}", c.id));
            }
            if !clustered.insert(a.as_str()) {
                return bad(format!("agency {a:?} is in two clusters"));
            }
        }
    }
    if clustered != ids {
        return bad("clusters must partition the agencies");
    }
    Ok(f)
}

fn seats_of<'a>(f: &'a IcFixture, agencies: &[&str]) -> Vec<Seat<'a>> {
    let mut out = Vec::new();
    for a in &f.agencies {
        if agencies.contains(&a.id.as_str()) {
            for inst in &a.instruments {
                out.push(Seat { agency: &a.id, inst });
            }
        }
    }
    out
}

fn stance_map(f: &IcFixture, kind: &str) -> BallotMap {
    let entries = f
        .ballot_stances
        .iter()
        .find(|s| s.kind == kind)
        .map(|s| s.entries.clone())
        .unwrap_or_default();
    BallotMap { entries }
}

fn institution_report(
    f: &IcFixture,
    carrier: &Carrier,
    name: &str,
    agencies: &[&str],
    ballot: bool,
) -> Result<InstitutionReport, IcError> {
    let seats = seats_of(f, agencies);
    let raw = Institution::new(
        carrier.clone(),
        seats
            .iter()
            .map(|s| Presentation::new(s.inst.table.clone()))
            .collect(),
    )?;
    let ins = if ballot {
        let maps: Vec<BallotMap> = seats.iter().map(|s| stance_map(f, &s.inst.kind)).collect();
        raw.ballot_compress(&maps)?
    } else {
        raw
    };
    let mut total_cost: u64 = 0;
    for s in &seats {
        total_cost = total_cost
            .checked_add(s.inst.cost)
            .ok_or_else(|| IcError::Fixture("total cost overflow".into()))?;
    }
    let mut questions = Vec::new();
    for q in &f.questions {
        let qt = Presentation::new(q.table.clone());
        let knows = ins.knows(&qt)?;
        let mut alone = Vec::new();
        for (p, s) in seats.iter().enumerate() {
            if ins.member_knows(p, &qt)? {
                alone.push(s.label());
            }
        }
        let mut pivotal_seats = Vec::new();
        let mut pivotal_agencies = Vec::new();
        if knows {
            for (p, s) in seats.iter().enumerate() {
                if !ins.knows_after_removal(&qt, &[p])? {
                    pivotal_seats.push(s.label());
                }
            }
            for a in agencies {
                let pos: Vec<usize> = seats
                    .iter()
                    .enumerate()
                    .filter(|(_, s)| s.agency == *a)
                    .map(|(p, _)| p)
                    .collect();
                if !pos.is_empty() && !ins.knows_after_removal(&qt, &pos)? {
                    pivotal_agencies.push((*a).to_string());
                }
            }
        }
        questions.push(QuestionReport {
            question: q.name.clone(),
            knows,
            unresolved_pair: ins.unresolved_pair(&qt)?,
            robustness: ins.robustness(&qt)?,
            exceeds: ins.exceeds(&qt)?,
            seats_knowing_alone: alone,
            pivotal_seats,
            pivotal_agencies,
        });
    }
    Ok(InstitutionReport {
        institution: name.to_string(),
        agencies: agencies.iter().map(|a| (*a).to_string()).collect(),
        seats: seats
            .iter()
            .map(|s| SeatInfo {
                seat: s.label(),
                agency: s.agency.to_string(),
                kind: s.inst.kind.clone(),
                cost: s.inst.cost,
            })
            .collect(),
        total_cost,
        class_count: ins.class_count(),
        questions,
    })
}

/// Build the full report for a fixture.
pub fn build_report(f: &IcFixture) -> Result<IcReport, IcError> {
    let mut pts = Vec::new();
    for c in &f.carrier {
        pts.push(c.point);
    }
    let carrier = Carrier::new(pts.clone())?;
    let all: Vec<&str> = f.agencies.iter().map(|a| a.id.as_str()).collect();

    let fused = institution_report(f, &carrier, "ic_fused", &all, false)?;
    let ballot = institution_report(f, &carrier, "ic_ballot", &all, true)?;
    let mut by_agency = Vec::new();
    for a in &all {
        by_agency.push(institution_report(f, &carrier, &format!("agency_{a}"), &[*a], false)?);
    }
    let mut by_cluster = Vec::new();
    for c in &f.stovepipe_clusters {
        let ids: Vec<&str> = c.agencies.iter().map(String::as_str).collect();
        by_cluster.push(institution_report(
            f,
            &carrier,
            &format!("cluster_{}", c.id),
            &ids,
            false,
        )?);
    }

    // Pair redundancy of the fused institution (L1's r), independent of any question.
    let seats = seats_of(f, &all);
    let fused_ins = Institution::new(
        carrier.clone(),
        seats
            .iter()
            .map(|s| Presentation::new(s.inst.table.clone()))
            .collect(),
    )?;
    let mut pair_redundancy_fused = Vec::new();
    for (i, &x) in pts.iter().enumerate() {
        for &y in &pts[i + 1..] {
            pair_redundancy_fused.push(PairRedundancy {
                pair: (x, y),
                r: fused_ins.redundancy(x, y)?,
            });
        }
    }

    let mut comparisons = Vec::new();
    for (qi, q) in f.questions.iter().enumerate() {
        let agencies_knowing_alone: Vec<String> = by_agency
            .iter()
            .filter(|r| r.questions[qi].knows)
            .map(|r| r.agencies[0].clone())
            .collect();
        let clusters_knowing_alone: Vec<String> = by_cluster
            .iter()
            .filter(|r| r.questions[qi].knows)
            .map(|r| r.institution.clone())
            .collect();
        let fused_knows = fused.questions[qi].knows;
        let ballot_knows = ballot.questions[qi].knows;
        comparisons.push(Comparison {
            question: q.name.clone(),
            fused_knows,
            fused_only_vs_agencies: fused_knows && agencies_knowing_alone.is_empty(),
            agencies_knowing_alone,
            clusters_knowing_alone,
            ballot_knows,
            ballot_loses: fused_knows && !ballot_knows,
        });
    }

    let configurations = vec![
        ConfigurationReport {
            configuration: "fused".into(),
            description: "One institution of every seat of every agency; the joint presentation.".into(),
            institutions: vec![fused],
        },
        ConfigurationReport {
            configuration: "stovepipe_by_agency".into(),
            description: "Each agency alone, with only its own seats.".into(),
            institutions: by_agency,
        },
        ConfigurationReport {
            configuration: "stovepipe_by_cluster".into(),
            description: "Each declared cluster alone, with only its own seats.".into(),
            institutions: by_cluster,
        },
        ConfigurationReport {
            configuration: "ballot".into(),
            description: "Every seat casts f o m with f its declared stance; the rule sees ballots only (plan L3).".into(),
            institutions: vec![ballot],
        },
    ];

    Ok(IcReport {
        schema: REPORT_SCHEMA.into(),
        fixture_schema: f.schema.clone(),
        model_status: f.model_status.clone(),
        authority_effect: "None".into(),
        claim_status: "VERIFIED_FINITE for the supplied synthetic fixture only; not a statement about any real agency".into(),
        carrier: pts,
        pair_redundancy_fused,
        configurations,
        comparisons,
    })
}

/// Fixture text to report bytes: pretty JSON with sorted-by-construction field order and a
/// final newline. Deterministic.
pub fn render_report_json(fixture_json: &str) -> Result<String, IcError> {
    let f = parse_fixture(fixture_json)?;
    let report = build_report(&f)?;
    let mut s = serde_json::to_string_pretty(&report).map_err(|_| IcError::Serialization)?;
    s.push('\n');
    Ok(s)
}
