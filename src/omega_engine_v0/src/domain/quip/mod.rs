//! QUIP: a weighted set of readings of one prompt, and the state built on it.
//!
//! This is ordinary linear algebra on sampled text. It does not claim that
//! language or a model is physically quantum. Low entropy says the readings
//! agree. It does not say they are right, so no value here accepts an answer.
//! Floating-point values are diagnostics. AuthorityEffect is always None.

pub mod ablate;
pub mod ask;
pub mod coarse;
pub mod conflict;
pub mod report;
pub mod state;

pub use ablate::{leave_one_out, PartEffect};
pub use ask::{best_question, expected_drop, Question, QuestionScore};
pub use coarse::{literal_demand, renormalize_levels, LevelRecord};
pub use conflict::{group_claims, two_camps, ClaimGroups, PairVerdict, TwoCamps};
pub use report::{assess, QuipReport, QuipRoute};
pub use state::{divergence_bits, QuipState, Reading, Terms};

/// Every way a QUIP computation is refused. A refusal is never read as zero.
#[derive(Clone, Debug, PartialEq)]
pub enum QuipRefusal {
    NoReadings,
    ZeroWeight,
    BadFeatures(&'static str),
    BadTerms(&'static str),
    /// The two sides were not measured on the same terms.
    TermsDiffer,
    BadPair(&'static str),
    BadLikelihood(&'static str),
    BadText(&'static str),
    /// Compression level (0-based) lost these protected facts.
    LostFacts { level: usize, facts: Vec<String> },
}
