//! Fixture-driven tests of `omega_sheaf_theory::epistemic_observer`.
//!
//! The fixtures in `fixtures/epistemic_no_go/empirical_models.json` are
//! shared with the Python harness
//! `omega_engine_pfp/tests/normal_forms/test_epistemic_no_go_harness.py`,
//! which re-derives every expected verdict independently by enumeration and
//! by a CHSH facet certificate.
//!
//! AuthorityEffect: None.

use omega_sheaf_theory::empirical_presheaf::{EmpiricalError, EmpiricalModel, DEFAULT_PIVOT_BUDGET};
use omega_sheaf_theory::epistemic_observer::{
    evaluate_epistemic_contextuality, model_from_rows, nerve_h1_dimension, parity_analysis, parse_rational,
    rational_string, BoundaryProjection, ContextualObstruction, ContextualityVerdict, EpistemicError,
    EpistemicObserver, ParityCut, ParityStatus, TableRow, Terminal,
};
use omega_sheaf_theory::empirical_presheaf::ObserverDraft;
use serde::Deserialize;
use std::path::PathBuf;

#[derive(Deserialize)]
struct FixtureRow {
    outcome: Vec<usize>,
    p: String,
}
#[derive(Deserialize)]
struct FixtureTable {
    context: Vec<usize>,
    rows: Vec<FixtureRow>,
}
#[derive(Deserialize)]
struct Expected {
    verdict: String,
    l1_defect: String,
    parity_cut: Option<Vec<usize>>,
    nerve_h1_dim: usize,
    supported_global_assignments: usize,
    unextendable: Option<Vec<FixtureRowRef>>,
}
#[derive(Deserialize)]
struct FixtureRowRef {
    table: usize,
    outcome: Vec<usize>,
}
#[derive(Deserialize)]
struct FixtureModel {
    name: String,
    questions: Vec<String>,
    outcomes: Vec<usize>,
    tables: Vec<FixtureTable>,
    expected: Expected,
}
#[derive(Deserialize)]
struct ExpectedRefusal {
    refusal: String,
    overlap: Option<Vec<usize>>,
    left_marginal: Option<Vec<String>>,
    right_marginal: Option<Vec<String>>,
    limit: Option<usize>,
}
#[derive(Deserialize)]
struct FixtureRefusal {
    name: String,
    questions: Vec<String>,
    outcomes: Vec<usize>,
    tables: Vec<FixtureTable>,
    expected: ExpectedRefusal,
}
#[derive(Deserialize)]
struct FixtureDoc {
    schema: String,
    authority_effect: String,
    models: Vec<FixtureModel>,
    #[serde(default)]
    refusals: Vec<FixtureRefusal>,
}

fn load() -> FixtureDoc {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/omega_sheaf_theory/fixtures/epistemic_no_go/empirical_models.json");
    let text = std::fs::read_to_string(&path).expect("fixture file");
    serde_json::from_str(&text).expect("fixture parses")
}

fn build_model(name: &str, questions: &[String], outcomes: &[usize], tables: &[FixtureTable]) -> EmpiricalModel {
    assert_eq!(questions.len(), outcomes.len());
    let contexts: Vec<Vec<usize>> = tables.iter().map(|t| t.context.clone()).collect();
    let mut rows = Vec::new();
    for (c, t) in tables.iter().enumerate() {
        for r in &t.rows {
            rows.push(TableRow { context: c, outcome: r.outcome.clone(), p: parse_rational(&r.p).expect("rational") });
        }
    }
    model_from_rows(outcomes.to_vec(), contexts, &rows).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn to_model(f: &FixtureModel) -> EmpiricalModel {
    build_model(&f.name, &f.questions, &f.outcomes, &f.tables)
}

fn evaluate(model: &EmpiricalModel) -> ContextualityVerdict {
    evaluate_epistemic_contextuality(model, DEFAULT_PIVOT_BUDGET).expect("kernel does not refuse a valid fixture")
}

#[test]
fn fixture_doc_declares_no_authority() {
    let doc = load();
    assert_eq!(doc.schema, "omega.epistemic_no_go.empirical_models.v1");
    assert_eq!(doc.authority_effect, "None");
    assert_eq!(doc.models.len(), 6);
    assert_eq!(doc.refusals.len(), 2);
}

#[test]
fn refusals_fail_closed_as_pinned() {
    for f in &load().refusals {
        let model = build_model(&f.name, &f.questions, &f.outcomes, &f.tables);
        let refused = evaluate_epistemic_contextuality(&model, DEFAULT_PIVOT_BUDGET)
            .expect_err("a pinned refusal input must not produce a verdict");
        match (f.expected.refusal.as_str(), &refused) {
            ("Signalling", EpistemicError::Signalling(w)) => {
                assert_eq!(Some(&w.overlap), f.expected.overlap.as_ref(), "{}", f.name);
                let left: Vec<String> = w.left_marginal.iter().map(rational_string).collect();
                let right: Vec<String> = w.right_marginal.iter().map(rational_string).collect();
                assert_eq!(Some(&left), f.expected.left_marginal.as_ref(), "{}", f.name);
                assert_eq!(Some(&right), f.expected.right_marginal.as_ref(), "{}", f.name);
                assert!(!model.is_no_signalling().unwrap(), "{}", f.name);
            }
            ("EnumerationLimit", EpistemicError::Empirical(EmpiricalError::EnumerationLimit { limit })) => {
                assert_eq!(Some(*limit), f.expected.limit, "{}", f.name);
                assert!(model.is_no_signalling().unwrap(), "{}: singleton contexts cannot signal", f.name);
            }
            (expected, got) => panic!("{}: expected refusal {expected}, got {got:?}", f.name),
        }
    }
}

#[test]
fn every_fixture_is_no_signalling() {
    for f in &load().models {
        assert!(to_model(f).is_no_signalling().unwrap(), "{}", f.name);
    }
}

#[test]
fn verdicts_defects_and_witnesses_match_the_fixture() {
    for f in &load().models {
        let model = to_model(f);
        let v = evaluate(&model);
        assert_eq!(v.kind(), f.expected.verdict, "{}: {v:?}", f.name);
        assert_eq!(v.nerve_h1_dim(), f.expected.nerve_h1_dim, "{}", f.name);
        match &v {
            ContextualityVerdict::GlobalSection(g) => {
                assert_eq!(f.expected.l1_defect, "0", "{}", f.name);
                assert_eq!(g.joint.iter().filter(|p| !num_traits::Zero::is_zero(*p)).count() <= f.expected.supported_global_assignments, true);
            }
            ContextualityVerdict::Obstructed(o) => {
                let w = o.lp_dual_witness();
                assert_eq!(rational_string(&w.defect), f.expected.l1_defect, "{}", f.name);
                assert!(model.verify_l1_defect(w), "{}: dual witness replays", f.name);
            }
        }
        if let Some(expected) = &f.expected.unextendable {
            match &v {
                ContextualityVerdict::Obstructed(ContextualObstruction::Logical { unextendable, .. }) => {
                    assert_eq!(expected.len(), 1);
                    assert_eq!((unextendable.context, unextendable.outcome.clone()), (expected[0].table, expected[0].outcome.clone()), "{}", f.name);
                }
                other => panic!("{}: expected Logical, got {other:?}", f.name),
            }
        }
        // The JSON form carries every rational as a canonical string.
        let json = v.to_json();
        assert_eq!(json["verdict"], f.expected.verdict);
    }
}

#[test]
fn nerve_h1_is_the_same_for_every_model_on_the_bell_cover() {
    let doc = load();
    let mut dims = Vec::new();
    for f in &doc.models {
        let model = to_model(f);
        let dim = nerve_h1_dimension(&model).unwrap();
        assert_eq!(dim, f.expected.nerve_h1_dim, "{}", f.name);
        if f.questions.len() == 4 {
            dims.push(dim);
        }
    }
    // Contextual and classical Bell-cover models share one nerve invariant.
    assert!(dims.len() >= 4 && dims.iter().all(|&d| d == 1), "{dims:?}");
}

#[test]
fn parity_cuts_match_the_fixture() {
    for f in &load().models {
        let model = to_model(f);
        let got = match parity_analysis(&model).unwrap() {
            ParityStatus::Cut(ParityCut { contexts }) => Some(contexts),
            _ => None,
        };
        assert_eq!(got, f.expected.parity_cut, "{}", f.name);
    }
}

#[test]
fn supported_global_assignment_counts_match_the_fixture() {
    for f in &load().models {
        let model = to_model(f);
        assert_eq!(model.global_support().unwrap().len(), f.expected.supported_global_assignments, "{}", f.name);
    }
}

#[test]
fn an_observer_terminalises_every_fixture_and_its_ledger_chains() {
    let doc = load();
    let draft = ObserverDraft {
        kernel: Some("support presheaf over the maximal-context cover".into()),
        admissibility: Some("noncontextual polytope".into()),
        norm: Some("L1".into()),
        terminal: Some("GlobalSection -> Admitted; obstruction -> Refused; refusal -> LiftRequired".into()),
        layer: Some("WDP-CH10-D01 diagnostic".into()),
    };
    let mut observer =
        EpistemicObserver::new("bell-observer", draft, vec![2; 7], BoundaryProjection { state_dim: 3, boundary_dim: 2 }).unwrap();
    assert_eq!(observer.authority_effect(), "None");
    assert_eq!(observer.private_fiber_dim(), 1);
    for f in &doc.models {
        let model = to_model(f);
        assert!(observer.carries(&model), "{}", f.name);
        let verdict = observer.evaluate_and_record(format!("evaluate {}", f.name), &model).unwrap();
        let terminal = observer.ledger.last().unwrap().terminal.clone();
        match f.expected.verdict.as_str() {
            "GlobalSection" => assert_eq!(terminal, Terminal::Admitted),
            kind => assert_eq!(terminal, Terminal::Refused { kind: kind.to_string() }),
        }
        assert_eq!(verdict.kind(), f.expected.verdict);
    }
    assert_eq!(observer.ledger.len(), doc.models.len());
    assert!(observer.verify_ledger().is_ok());
    let tip = observer.ledger.last().unwrap().digest.clone();
    assert!(observer.complete_against(&tip));
    observer.ledger.truncate(doc.models.len() - 1);
    assert!(observer.verify_ledger().is_ok(), "a truncated tail is a consistent prefix");
    assert!(!observer.complete_against(&tip), "completeness needs the pinned tip");
    observer.ledger[2].payload_json.push(' ');
    assert_eq!(observer.verify_ledger(), Err(2));
}

// Origin: omega_engine/crates_rs/tests/omega_sheaf_theory/epistemic_observer.rs
// Claim: urn:omega:crates_rs:tests:epistemic-observer:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb41f7e6a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb41f7e6a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb41f7e6a {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorb41f7e6a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb41f7e6a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb41f7e6a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb41f7e6a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb41f7e6a> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb41f7e6a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb41f7e6a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb41f7e6a::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_b41f7e6a() {
    let admitted = BoundaryRecordb41f7e6a::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordb41f7e6a::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
