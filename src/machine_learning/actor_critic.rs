//! `actor_critic` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_46a57be5;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_46a57be5<T> = std::result::Result<T, BoundaryError_46a57be5>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `actor_critic` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ActorCritic {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ActorCritic {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ActorCritic::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ActorCritic::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/machine_learning/src/actor_critic.rs
// Claim: urn:omega:ml:actor-critic:td-advantage:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TdAdvantage {
    steps: usize,
    advantage_sum: i64,
    telescoping_sum: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TdAdvantageError {
    EmptyLabel,
    EmptyTrajectory,
    DegreeMismatch { degree: usize, rewards: usize },
    ValueCountMismatch { rewards: usize, values: usize },
    AdvantageCountMismatch { rewards: usize, advantages: usize },
    Overflow { index: usize },
    AdvantageMismatch { index: usize, computed: i64, claimed: i64 },
    TelescopeMismatch { advantage_sum: i64, telescoping_sum: i64 },
}

// Origin: code/rust/src/sciences/machine_learning/src/actor_critic.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:actor-critic:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TdAdvantageError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TdAdvantageError {}

fn validate_td_inputs(
    carrier: &ActorCritic,
    rewards: &[i64],
    values: &[i64],
    claimed_advantages: &[i64],
) -> Result<(), TdAdvantageError> {
    if carrier.label.is_empty() {
        return Err(TdAdvantageError::EmptyLabel);
    }
    if rewards.is_empty() {
        return Err(TdAdvantageError::EmptyTrajectory);
    }
    if rewards.len() != carrier.degree {
        return Err(TdAdvantageError::DegreeMismatch {
            degree: carrier.degree,
            rewards: rewards.len(),
        });
    }
    let expected_values = rewards.len().checked_add(1).ok_or(TdAdvantageError::Overflow { index: 0 })?;
    if values.len() != expected_values {
        return Err(TdAdvantageError::ValueCountMismatch {
            rewards: rewards.len(),
            values: values.len(),
        });
    }
    if claimed_advantages.len() != rewards.len() {
        return Err(TdAdvantageError::AdvantageCountMismatch {
            rewards: rewards.len(),
            advantages: claimed_advantages.len(),
        });
    }
    Ok(())
}

fn verify_td_step(
    index: usize,
    rewards: &[i64],
    values: &[i64],
    claimed_advantages: &[i64],
) -> Result<(i64, i64), TdAdvantageError> {
    let reward = *rewards.get(index).ok_or(TdAdvantageError::Overflow { index })?;
    let value = *values.get(index).ok_or(TdAdvantageError::Overflow { index })?;
    let next = *values.get(index + 1).ok_or(TdAdvantageError::Overflow { index })?;
    let claimed = *claimed_advantages.get(index).ok_or(TdAdvantageError::Overflow { index })?;
    let computed = reward
        .checked_add(next)
        .and_then(|v| v.checked_sub(value))
        .ok_or(TdAdvantageError::Overflow { index })?;
    if computed != claimed {
        return Err(TdAdvantageError::AdvantageMismatch { index, computed, claimed });
    }
    Ok((reward, claimed))
}

fn sum_td_trajectory(
    rewards: &[i64],
    values: &[i64],
    claimed_advantages: &[i64],
) -> Result<(i64, i64), TdAdvantageError> {
    let mut advantage_sum = 0i64;
    let mut reward_sum = 0i64;
    for index in 0..rewards.len() {
        let (reward, claimed) = verify_td_step(index, rewards, values, claimed_advantages)?;
        advantage_sum = advantage_sum.checked_add(claimed).ok_or(TdAdvantageError::Overflow { index })?;
        reward_sum = reward_sum.checked_add(reward).ok_or(TdAdvantageError::Overflow { index })?;
    }
    Ok((advantage_sum, reward_sum))
}

impl TdAdvantage {
    pub fn try_from_carrier(
        carrier: &ActorCritic,
        rewards: &[i64],
        values: &[i64],
        claimed_advantages: &[i64],
    ) -> Result<Self, TdAdvantageError> {
        validate_td_inputs(carrier, rewards, values, claimed_advantages)?;
        let (advantage_sum, reward_sum) = sum_td_trajectory(rewards, values, claimed_advantages)?;
        let first = *values.first().ok_or(TdAdvantageError::Overflow { index: 0 })?;
        let last = *values
            .get(rewards.len())
            .ok_or(TdAdvantageError::Overflow { index: rewards.len() })?;
        let telescoping_sum = reward_sum
            .checked_add(last)
            .and_then(|v| v.checked_sub(first))
            .ok_or(TdAdvantageError::Overflow { index: 0 })?;
        if advantage_sum != telescoping_sum {
            return Err(TdAdvantageError::TelescopeMismatch {
                advantage_sum,
                telescoping_sum,
            });
        }
        Ok(Self {
            steps: rewards.len(),
            advantage_sum,
            telescoping_sum,
        })
    }

    pub fn steps(&self) -> usize {
        self.steps
    }

    pub fn advantage_sum(&self) -> i64 {
        self.advantage_sum
    }

    pub fn telescoping_sum(&self) -> i64 {
        self.telescoping_sum
    }
}

#[cfg(test)]
mod td_advantage_tests {
    use super::*;

    #[test]
    fn telescopes_a_two_step_return() {
        let carrier = ActorCritic::new(2, "ac");
        let witness = TdAdvantage::try_from_carrier(&carrier, &[1, 2], &[10, 4, 7], &[-5, 5]);
        assert!(matches!(
            witness,
            Ok(ref w) if w.steps() == 2 && w.advantage_sum() == 0 && w.telescoping_sum() == 0
        ));
    }

    #[test]
    fn refuses_a_wrong_advantage_and_an_empty_label() {
        let carrier = ActorCritic::new(2, "ac");
        let wrong = TdAdvantage::try_from_carrier(&carrier, &[1, 2], &[10, 4, 7], &[0, 5]);
        assert!(matches!(
            wrong,
            Err(TdAdvantageError::AdvantageMismatch { index: 0, computed: -5, claimed: 0 })
        ));
        let unlabeled = TdAdvantage::try_from_carrier(&ActorCritic::new(1, ""), &[1], &[0, 1], &[2]);
        assert!(matches!(unlabeled, Err(TdAdvantageError::EmptyLabel)));
    }
}
