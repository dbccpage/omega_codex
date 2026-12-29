//! OEGOV003 `standard-proposal-v1`: the exact council decision rule, and pivotality.
//!
//! AuthorityEffect: None.
//!
//! This is the Rust port of the Python rule in
//! `omega_engine_governance/domain/council_deliberation/decision.py` and of its
//! pivotality report in `decision_pivotality.py` (retired 2026-11-08, readable at git
//! `7616a1e03`). The rule, over exact rational weights:
//!
//! * the electorate `E` is the sum of every seat weight, recused seats included;
//! * the participating weight `P` is the sum of the weights of the seats that cast a
//!   ballot (aye, nay or abstain);
//! * quorum holds iff `2 * P > E`; otherwise the outcome is `NO_QUORUM`;
//! * approval holds iff `2 * AYE > P`; otherwise the outcome is `REJECTED`;
//! * otherwise the outcome is `SUPPORTED_PROPOSAL`.
//!
//! Only a seat with role `VOTER` has positive weight, and only a `VOTER` that is not
//! recused may cast a ballot. Observer and Blackrod seats carry weight zero.
//!
//! No float appears here. Weights are `BigRational`, so there is no overflow to refuse
//! and no rounding to explain. Every refusal is a typed [`DecisionRefusal`] whose
//! [`code`](DecisionRefusal::code) is the Python `DomainInvariantError` code.
//!
//! **Pivotality.** A seat that may vote is *pivotal* iff changing only its position to
//! some other position changes the outcome. The positions are `AYE`, `NAY`, `ABSTAIN`
//! and `NOT_CAST` (no ballot). A recused seat, an observer and a Blackrod seat cannot
//! vote and are never pivotal. The pivotal seats are the attack surface of a vote.
//!
//! Scope: weights, roles, recusal, ballots, quorum, approval, outcome and pivotality.
//! The context digest, jurisdiction, appeal binding, signatures and receipt digest stay
//! in Python. Python reaches this module through the runtime actions
//! `council_standard_decision` and `council_decision_defend` (`council_decision_wire`); the two are held equal by
//! `tests/engine_contracts/council_standard_decision_parity.rs` against a frozen capture.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::BigInt;
use num_rational::BigRational;

/// The only policy this module decides.
pub const STANDARD_POLICY: &str = "standard-proposal-v1";

/// Longest accepted identifier, in characters.
pub const MAX_IDENTIFIER_LEN: usize = 256;

/// The positions a voting seat can take, in the order pivotality tries them.
pub const POSITIONS: [Position; 4] = [
    Position::Cast(VoteChoice::Aye),
    Position::Cast(VoteChoice::Nay),
    Position::Cast(VoteChoice::Abstain),
    Position::NotCast,
];

/// A typed refusal. [`code`](Self::code) is the Python `DomainInvariantError` code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecisionRefusal {
    /// The identifier has leading or trailing whitespace.
    InvalidDecisionIdentifier,
    /// The identifier is the empty string.
    EmptyIdentifier,
    /// The identifier is longer than 256 characters or has a character outside
    /// `[A-Za-z0-9_\-.:/]`.
    InvalidIdentifierPattern,
    /// The seat role or the recusal flag is not a recognised value.
    InvalidSeatRole,
    /// A weight was not an exact rational.
    ExactWeightRequired,
    /// A stored weight has a denominator that is not positive.
    InvalidStoredWeight,
    /// A voter's weight is not positive, or a non-voter's weight is not zero.
    InvalidSeatWeight,
    /// The policy id is not `standard-proposal-v1`.
    UnsupportedDecisionPolicy,
    /// The roster has no seat.
    FrozenElectorateRequired,
    /// Two seats share an id.
    DuplicateSeat,
    /// The seat weights sum to zero or less.
    EmptyElectorate,
    /// The vote choice is not `AYE`, `NAY` or `ABSTAIN`.
    InvalidVoteChoice,
    /// A ballot names a seat that is unknown, not a voter, or recused.
    IneligibleVoter,
    /// Two ballots name the same seat.
    DuplicateVote,
}

impl DecisionRefusal {
    /// The refusal code, identical to the Python `DomainInvariantError.code`.
    pub fn code(&self) -> &'static str {
        match self {
            Self::InvalidDecisionIdentifier => "INVALID_DECISION_IDENTIFIER",
            Self::EmptyIdentifier => "EMPTY_IDENTIFIER",
            Self::InvalidIdentifierPattern => "INVALID_IDENTIFIER_PATTERN",
            Self::InvalidSeatRole => "INVALID_SEAT_ROLE",
            Self::ExactWeightRequired => "EXACT_WEIGHT_REQUIRED",
            Self::InvalidStoredWeight => "INVALID_STORED_WEIGHT",
            Self::InvalidSeatWeight => "INVALID_SEAT_WEIGHT",
            Self::UnsupportedDecisionPolicy => "UNSUPPORTED_DECISION_POLICY",
            Self::FrozenElectorateRequired => "FROZEN_ELECTORATE_REQUIRED",
            Self::DuplicateSeat => "DUPLICATE_SEAT",
            Self::EmptyElectorate => "EMPTY_ELECTORATE",
            Self::InvalidVoteChoice => "INVALID_VOTE_CHOICE",
            Self::IneligibleVoter => "INELIGIBLE_VOTER",
            Self::DuplicateVote => "DUPLICATE_VOTE",
        }
    }
}

impl fmt::Display for DecisionRefusal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.code())
    }
}

impl std::error::Error for DecisionRefusal {}

/// Python's `str.isspace` set: Unicode white space plus the four separators U+001C..U+001F.
fn is_python_space(character: char) -> bool {
    character.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&character)
}

/// Validate a seat or ballot identifier exactly as the Python `require_identifier` does.
pub fn require_identifier(value: &str) -> Result<(), DecisionRefusal> {
    let starts_padded = value.chars().next().is_some_and(is_python_space);
    let ends_padded = value.chars().next_back().is_some_and(is_python_space);
    if starts_padded || ends_padded {
        return Err(DecisionRefusal::InvalidDecisionIdentifier);
    }
    if value.is_empty() {
        return Err(DecisionRefusal::EmptyIdentifier);
    }
    let allowed = |character: char| {
        character.is_ascii_alphanumeric() || matches!(character, '_' | '-' | '.' | ':' | '/')
    };
    if value.chars().count() > MAX_IDENTIFIER_LEN || !value.chars().all(allowed) {
        return Err(DecisionRefusal::InvalidIdentifierPattern);
    }
    Ok(())
}

/// A seat's role. Only `Voter` carries weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SeatRole {
    /// May hold positive weight and cast a ballot.
    Voter,
    /// Weight zero; cannot vote.
    Observer,
    /// Weight zero; cannot vote.
    Blackrod,
}

impl SeatRole {
    /// Parse the wire spelling; any other string is `InvalidSeatRole`.
    pub fn parse(text: &str) -> Result<Self, DecisionRefusal> {
        match text {
            "VOTER" => Ok(Self::Voter),
            "OBSERVER" => Ok(Self::Observer),
            "BLACKROD" => Ok(Self::Blackrod),
            _ => Err(DecisionRefusal::InvalidSeatRole),
        }
    }

    /// The wire spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Voter => "VOTER",
            Self::Observer => "OBSERVER",
            Self::Blackrod => "BLACKROD",
        }
    }
}

/// A cast ballot's choice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum VoteChoice {
    /// For the motion.
    Aye,
    /// Against the motion.
    Nay,
    /// Participates in quorum, adds no affirmative weight.
    Abstain,
}

impl VoteChoice {
    /// Parse the wire spelling; any other string is `InvalidVoteChoice`.
    pub fn parse(text: &str) -> Result<Self, DecisionRefusal> {
        match text {
            "AYE" => Ok(Self::Aye),
            "NAY" => Ok(Self::Nay),
            "ABSTAIN" => Ok(Self::Abstain),
            _ => Err(DecisionRefusal::InvalidVoteChoice),
        }
    }
}

/// A position a voting seat can hold: a cast ballot, or no ballot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Position {
    /// The seat cast this ballot.
    Cast(VoteChoice),
    /// The seat cast no ballot.
    NotCast,
}

/// The decision outcome under `standard-proposal-v1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// `2 * P <= E`.
    NoQuorum,
    /// Quorum, but `2 * AYE <= P`.
    Rejected,
    /// Quorum and `2 * AYE > P`.
    SupportedProposal,
}

impl Outcome {
    /// The wire spelling, identical to the Python outcome string.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NoQuorum => "NO_QUORUM",
            Self::Rejected => "REJECTED",
            Self::SupportedProposal => "SUPPORTED_PROPOSAL",
        }
    }
}

/// The outcome from the three exact weights: electorate, participating and aye.
pub fn outcome_from_weights(
    electorate: &BigRational,
    participating: &BigRational,
    aye: &BigRational,
) -> Outcome {
    let two = BigRational::from_integer(BigInt::from(2));
    if &two * participating <= *electorate {
        Outcome::NoQuorum
    } else if &two * aye <= *participating {
        Outcome::Rejected
    } else {
        Outcome::SupportedProposal
    }
}

fn zero() -> BigRational {
    BigRational::from_integer(BigInt::from(0))
}

/// Build an exact weight from a stored `[numerator, denominator]` pair.
///
/// A denominator that is not positive is `InvalidStoredWeight`, as in the Python codec.
pub fn weight_from_pair(
    numerator: BigInt,
    denominator: BigInt,
) -> Result<BigRational, DecisionRefusal> {
    if denominator <= BigInt::from(0) {
        return Err(DecisionRefusal::InvalidStoredWeight);
    }
    Ok(BigRational::new(numerator, denominator))
}

/// One seat of a frozen roster.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CouncilSeat {
    seat_id: String,
    weight: BigRational,
    role: SeatRole,
    recused: bool,
}

impl CouncilSeat {
    /// Admit a seat: a valid identifier, positive weight for a voter, zero otherwise.
    pub fn new(
        seat_id: &str,
        weight: BigRational,
        role: SeatRole,
        recused: bool,
    ) -> Result<Self, DecisionRefusal> {
        require_identifier(seat_id)?;
        let valid_weight = match role {
            SeatRole::Voter => weight > zero(),
            SeatRole::Observer | SeatRole::Blackrod => weight == zero(),
        };
        if !valid_weight {
            return Err(DecisionRefusal::InvalidSeatWeight);
        }
        Ok(Self {
            seat_id: seat_id.to_string(),
            weight,
            role,
            recused,
        })
    }

    /// The seat id.
    pub fn seat_id(&self) -> &str {
        &self.seat_id
    }

    /// The exact weight.
    pub fn weight(&self) -> &BigRational {
        &self.weight
    }

    /// The role.
    pub fn role(&self) -> SeatRole {
        self.role
    }

    /// Whether the seat is recused (it keeps its weight in the electorate).
    pub fn recused(&self) -> bool {
        self.recused
    }

    fn may_vote(&self) -> bool {
        self.role == SeatRole::Voter && !self.recused
    }
}

/// One cast ballot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ballot<'a> {
    /// The seat that cast it.
    pub seat_id: &'a str,
    /// Its choice.
    pub choice: VoteChoice,
}

/// The three exact weights and the outcome they decide.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tally {
    /// Sum of every seat weight.
    pub electorate: BigRational,
    /// Sum of the weights of the seats that cast a ballot.
    pub participating: BigRational,
    /// Sum of the weights of the seats that cast `AYE`.
    pub aye: BigRational,
    /// The outcome under `standard-proposal-v1`.
    pub outcome: Outcome,
}

/// A validated decision: a frozen roster and the ballots cast against it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StandardDecision {
    seats: Vec<CouncilSeat>,
    cast: BTreeMap<String, VoteChoice>,
}

impl StandardDecision {
    /// Admit a roster and its ballots under `policy_id`.
    ///
    /// Refusals are raised in the order the Python rule raises them: the policy, an
    /// empty roster, a duplicate seat, an empty electorate, then each ballot in turn
    /// (identifier, eligibility, duplicate). The seats are kept sorted by id.
    pub fn new(
        policy_id: &str,
        seats: Vec<CouncilSeat>,
        ballots: &[Ballot<'_>],
    ) -> Result<Self, DecisionRefusal> {
        if policy_id != STANDARD_POLICY {
            return Err(DecisionRefusal::UnsupportedDecisionPolicy);
        }
        if seats.is_empty() {
            return Err(DecisionRefusal::FrozenElectorateRequired);
        }
        let ids: BTreeSet<&str> = seats.iter().map(CouncilSeat::seat_id).collect();
        if ids.len() != seats.len() {
            return Err(DecisionRefusal::DuplicateSeat);
        }
        let electorate = seats.iter().fold(zero(), |sum, seat| sum + seat.weight());
        if electorate <= zero() {
            return Err(DecisionRefusal::EmptyElectorate);
        }
        let mut seats = seats;
        seats.sort_by(|left, right| left.seat_id.cmp(&right.seat_id));

        let mut cast: BTreeMap<String, VoteChoice> = BTreeMap::new();
        for ballot in ballots {
            require_identifier(ballot.seat_id)?;
        }
        for ballot in ballots {
            let seat = seats.iter().find(|seat| seat.seat_id == ballot.seat_id);
            if !seat.is_some_and(CouncilSeat::may_vote) {
                return Err(DecisionRefusal::IneligibleVoter);
            }
            if cast.insert(ballot.seat_id.to_string(), ballot.choice).is_some() {
                return Err(DecisionRefusal::DuplicateVote);
            }
        }
        Ok(Self { seats, cast })
    }

    /// The seats, sorted by id.
    pub fn seats(&self) -> &[CouncilSeat] {
        &self.seats
    }

    /// The exact weights and the outcome.
    pub fn tally(&self) -> Tally {
        let electorate = self.seats.iter().fold(zero(), |sum, seat| sum + seat.weight());
        let participating = self
            .seats
            .iter()
            .filter(|seat| self.cast.contains_key(seat.seat_id()))
            .fold(zero(), |sum, seat| sum + seat.weight());
        let aye = self
            .seats
            .iter()
            .filter(|seat| self.cast.get(seat.seat_id()) == Some(&VoteChoice::Aye))
            .fold(zero(), |sum, seat| sum + seat.weight());
        let outcome = outcome_from_weights(&electorate, &participating, &aye);
        Tally {
            electorate,
            participating,
            aye,
            outcome,
        }
    }

    /// The outcome under `standard-proposal-v1`.
    pub fn outcome(&self) -> Outcome {
        self.tally().outcome
    }

    /// Ids of the seats whose single-position change alters the outcome, sorted by id.
    ///
    /// A seat is pivotal iff some position other than its current one (`AYE`, `NAY`,
    /// `ABSTAIN`, `NOT_CAST`) gives a different outcome. Recused seats, observers and
    /// Blackrod seats cannot vote and are never pivotal.
    pub fn pivotal_seats(&self) -> Vec<String> {
        let tally = self.tally();
        let mut pivotal = Vec::new();
        for seat in self.seats.iter().filter(|seat| seat.may_vote()) {
            let held = match self.cast.get(seat.seat_id()) {
                Some(choice) => Position::Cast(*choice),
                None => Position::NotCast,
            };
            let changes_outcome = POSITIONS.iter().filter(|position| **position != held).any(
                |position| {
                    let mut participating = tally.participating.clone();
                    let mut aye = tally.aye.clone();
                    if held != Position::NotCast {
                        participating = participating - seat.weight();
                    }
                    if held == Position::Cast(VoteChoice::Aye) {
                        aye = aye - seat.weight();
                    }
                    if *position != Position::NotCast {
                        participating = participating + seat.weight();
                    }
                    if *position == Position::Cast(VoteChoice::Aye) {
                        aye = aye + seat.weight();
                    }
                    outcome_from_weights(&tally.electorate, &participating, &aye) != tally.outcome
                },
            );
            if changes_outcome {
                pivotal.push(seat.seat_id().to_string());
            }
        }
        pivotal
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn weight(numerator: i64, denominator: i64) -> BigRational {
        weight_from_pair(BigInt::from(numerator), BigInt::from(denominator)).unwrap()
    }

    fn voter(id: &str, numerator: i64, denominator: i64) -> CouncilSeat {
        CouncilSeat::new(id, weight(numerator, denominator), SeatRole::Voter, false).unwrap()
    }

    fn ballot<'a>(seat_id: &'a str, choice: VoteChoice) -> Ballot<'a> {
        Ballot { seat_id, choice }
    }

    fn decide(seats: Vec<CouncilSeat>, ballots: &[Ballot<'_>]) -> StandardDecision {
        StandardDecision::new(STANDARD_POLICY, seats, ballots).unwrap()
    }

    #[test]
    fn quorum_needs_strictly_more_than_half_of_the_electorate() {
        let seats = vec![voter("A", 1, 1), voter("B", 1, 1)];
        let tie = decide(seats.clone(), &[ballot("A", VoteChoice::Aye)]);
        assert_eq!(tie.outcome(), Outcome::NoQuorum);
        let both = decide(
            seats,
            &[ballot("A", VoteChoice::Aye), ballot("B", VoteChoice::Aye)],
        );
        assert_eq!(both.outcome(), Outcome::SupportedProposal);
    }

    #[test]
    fn approval_needs_strictly_more_than_half_of_the_participants() {
        let seats = vec![voter("A", 1, 1), voter("B", 1, 1), voter("C", 1, 1)];
        let tie = decide(
            seats.clone(),
            &[ballot("A", VoteChoice::Aye), ballot("B", VoteChoice::Nay)],
        );
        assert_eq!(tie.outcome(), Outcome::Rejected);
        let abstained = decide(
            seats,
            &[ballot("A", VoteChoice::Aye), ballot("B", VoteChoice::Abstain)],
        );
        assert_eq!(abstained.outcome(), Outcome::Rejected);
    }

    #[test]
    fn a_recused_seat_keeps_its_weight_in_the_electorate() {
        let recused = CouncilSeat::new("B", weight(1, 1), SeatRole::Voter, true).unwrap();
        let decision = decide(vec![voter("A", 1, 1), recused], &[ballot("A", VoteChoice::Aye)]);
        let tally = decision.tally();
        assert_eq!(tally.electorate, weight(2, 1));
        assert_eq!(tally.participating, weight(1, 1));
        assert_eq!(tally.outcome, Outcome::NoQuorum);
    }

    #[test]
    fn equal_fractions_in_different_spellings_are_the_same_weight() {
        assert_eq!(weight(2, 4), weight(1, 2));
        let decision = decide(
            vec![voter("A", 2, 4), voter("B", 3, 6), voter("C", 1, 2)],
            &[ballot("A", VoteChoice::Aye), ballot("B", VoteChoice::Aye)],
        );
        assert_eq!(decision.tally().aye, weight(1, 1));
        assert_eq!(decision.outcome(), Outcome::SupportedProposal);
    }

    #[test]
    fn weights_beyond_sixty_four_bits_neither_overflow_nor_round() {
        let huge = BigInt::from(u64::MAX) * BigInt::from(u64::MAX);
        let seats = vec![
            CouncilSeat::new(
                "A",
                weight_from_pair(huge.clone(), BigInt::from(3)).unwrap(),
                SeatRole::Voter,
                false,
            )
            .unwrap(),
            voter("B", 1, 1),
        ];
        let decision = decide(seats, &[ballot("B", VoteChoice::Aye)]);
        assert_eq!(decision.outcome(), Outcome::NoQuorum);
        assert_eq!(decision.pivotal_seats(), vec!["A".to_string()]);
    }

    #[test]
    fn nonpositive_and_misplaced_weights_are_refused() {
        for (numerator, denominator) in [(0, 1), (-1, 1)] {
            let refused = CouncilSeat::new(
                "A",
                weight(numerator, denominator),
                SeatRole::Voter,
                false,
            );
            assert_eq!(refused, Err(DecisionRefusal::InvalidSeatWeight));
        }
        for role in [SeatRole::Observer, SeatRole::Blackrod] {
            let refused = CouncilSeat::new("watcher", weight(1, 1), role, false);
            assert_eq!(refused, Err(DecisionRefusal::InvalidSeatWeight));
            assert!(CouncilSeat::new("watcher", weight(0, 1), role, false).is_ok());
        }
        assert_eq!(
            weight_from_pair(BigInt::from(1), BigInt::from(0)),
            Err(DecisionRefusal::InvalidStoredWeight)
        );
        assert_eq!(
            weight_from_pair(BigInt::from(1), BigInt::from(-2)),
            Err(DecisionRefusal::InvalidStoredWeight)
        );
    }

    #[test]
    fn vote_choices_and_roles_are_exact_spellings() {
        for text in ["aye", "YES", "unknown", "", "AYE "] {
            assert_eq!(VoteChoice::parse(text), Err(DecisionRefusal::InvalidVoteChoice));
        }
        for text in ["voter", "SENATOR", ""] {
            assert_eq!(SeatRole::parse(text), Err(DecisionRefusal::InvalidSeatRole));
        }
        assert_eq!(VoteChoice::parse("ABSTAIN"), Ok(VoteChoice::Abstain));
        assert_eq!(SeatRole::parse("BLACKROD").map(SeatRole::as_str), Ok("BLACKROD"));
    }

    #[test]
    fn unsupported_policy_empty_roster_and_duplicates_are_refused_in_order() {
        let seats = || vec![voter("A", 1, 1)];
        for policy in ["structural", "emergency", ""] {
            assert_eq!(
                StandardDecision::new(policy, seats(), &[]),
                Err(DecisionRefusal::UnsupportedDecisionPolicy)
            );
        }
        assert_eq!(
            StandardDecision::new("structural", vec![], &[]),
            Err(DecisionRefusal::UnsupportedDecisionPolicy)
        );
        assert_eq!(
            StandardDecision::new(STANDARD_POLICY, vec![], &[]),
            Err(DecisionRefusal::FrozenElectorateRequired)
        );
        assert_eq!(
            StandardDecision::new(STANDARD_POLICY, vec![voter("A", 1, 1), voter("A", 2, 1)], &[]),
            Err(DecisionRefusal::DuplicateSeat)
        );
        let observer = |id: &str| {
            CouncilSeat::new(id, weight(0, 1), SeatRole::Observer, false).unwrap()
        };
        assert_eq!(
            StandardDecision::new(STANDARD_POLICY, vec![observer("O")], &[]),
            Err(DecisionRefusal::EmptyElectorate)
        );
    }

    #[test]
    fn ineligible_and_repeated_ballots_are_refused() {
        let recused = CouncilSeat::new("R", weight(1, 1), SeatRole::Voter, true).unwrap();
        let observer = CouncilSeat::new("O", weight(0, 1), SeatRole::Observer, false).unwrap();
        let seats = vec![voter("A", 1, 1), recused, observer];
        for stranger in ["Z", "R", "O"] {
            assert_eq!(
                StandardDecision::new(
                    STANDARD_POLICY,
                    seats.clone(),
                    &[ballot(stranger, VoteChoice::Aye)]
                ),
                Err(DecisionRefusal::IneligibleVoter)
            );
        }
        assert_eq!(
            StandardDecision::new(
                STANDARD_POLICY,
                seats,
                &[ballot("A", VoteChoice::Aye), ballot("A", VoteChoice::Nay)]
            ),
            Err(DecisionRefusal::DuplicateVote)
        );
    }

    #[test]
    fn identifiers_follow_the_python_pattern() {
        for good in ["A", "a-B_c.d:e/f", &"a".repeat(256)] {
            assert_eq!(require_identifier(good), Ok(()));
        }
        assert_eq!(require_identifier(""), Err(DecisionRefusal::EmptyIdentifier));
        for padded in [" A", "A ", "A\n", "\u{1c}A", "\u{a0}A"] {
            assert_eq!(
                require_identifier(padded),
                Err(DecisionRefusal::InvalidDecisionIdentifier)
            );
        }
        for bad in ["A B", "A\u{e9}", &"a".repeat(257), "A,B"] {
            assert_eq!(
                require_identifier(bad),
                Err(DecisionRefusal::InvalidIdentifierPattern)
            );
        }
    }

    #[test]
    fn the_dictator_is_the_only_pivotal_seat() {
        let decision = decide(
            vec![voter("A", 5, 1), voter("B", 1, 1), voter("C", 1, 1)],
            &[
                ballot("A", VoteChoice::Aye),
                ballot("B", VoteChoice::Nay),
                ballot("C", VoteChoice::Nay),
            ],
        );
        assert_eq!(decision.outcome(), Outcome::SupportedProposal);
        assert_eq!(decision.pivotal_seats(), vec!["A".to_string()]);
    }

    #[test]
    fn a_dummy_seat_and_a_recused_seat_are_never_pivotal() {
        let recused = CouncilSeat::new("R", weight(5, 1), SeatRole::Voter, true).unwrap();
        let decision = decide(
            vec![
                voter("A", 2, 1),
                voter("B", 2, 1),
                voter("C", 1, 100),
                recused,
            ],
            &[
                ballot("A", VoteChoice::Aye),
                ballot("B", VoteChoice::Aye),
                ballot("C", VoteChoice::Aye),
            ],
        );
        assert!(decision.pivotal_seats().iter().all(|id| id != "C" && id != "R"));
    }

    #[test]
    fn staying_silent_is_a_position_for_pivotality() {
        // Four equal seats, two aye: NO_QUORUM. C and D can each reach quorum by voting.
        let decision = decide(
            vec![
                voter("A", 1, 1),
                voter("B", 1, 1),
                voter("C", 1, 1),
                voter("D", 1, 1),
            ],
            &[ballot("A", VoteChoice::Aye), ballot("B", VoteChoice::Aye)],
        );
        assert_eq!(decision.outcome(), Outcome::NoQuorum);
        assert_eq!(decision.pivotal_seats(), vec!["C".to_string(), "D".to_string()]);
    }

    #[test]
    fn pivotality_matches_a_brute_force_recount_over_small_rosters() {
        let weights = [weight(1, 2), weight(1, 1), weight(2, 1)];
        let states = [None, Some(VoteChoice::Aye), Some(VoteChoice::Nay), Some(VoteChoice::Abstain)];
        for w0 in &weights {
            for w1 in &weights {
                for w2 in &weights {
                    for s0 in states {
                        for s1 in states {
                            for s2 in states {
                                let ids = ["a", "b", "c"];
                                let held = [s0, s1, s2];
                                let seats: Vec<CouncilSeat> = [w0, w1, w2]
                                    .iter()
                                    .zip(ids)
                                    .map(|(w, id)| {
                                        CouncilSeat::new(id, (*w).clone(), SeatRole::Voter, false)
                                            .unwrap()
                                    })
                                    .collect();
                                let ballots_of = |positions: &[Option<VoteChoice>; 3]| {
                                    ids.iter()
                                        .zip(positions)
                                        .filter_map(|(id, p)| p.map(|choice| ballot(id, choice)))
                                        .collect::<Vec<_>>()
                                };
                                let current = decide(seats.clone(), &ballots_of(&held));
                                let mut expected = Vec::new();
                                for index in 0..3 {
                                    let moves_outcome = states.iter().any(|other| {
                                        if *other == held[index] {
                                            return false;
                                        }
                                        let mut moved = held;
                                        moved[index] = *other;
                                        decide(seats.clone(), &ballots_of(&moved)).outcome()
                                            != current.outcome()
                                    });
                                    if moves_outcome {
                                        expected.push(ids[index].to_string());
                                    }
                                }
                                assert_eq!(current.pivotal_seats(), expected);
                            }
                        }
                    }
                }
            }
        }
    }
}
