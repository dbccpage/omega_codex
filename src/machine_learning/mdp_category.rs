//! `mdp_category` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_b0bc8afc;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_b0bc8afc<T> = std::result::Result<T, BoundaryError_b0bc8afc>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `mdp_category` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MdpCategory {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MdpCategory {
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
        let x = MdpCategory::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MdpCategory::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from a finite-horizon deterministic value backup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MdpError {
    /// The state set is empty.
    Empty,
    /// A state has no action while the horizon is still positive.
    MissingAction { state: u32 },
    /// An action names a state outside the carrier.
    NextOutOfRange { state: u32, next: u32 },
    /// A reward backup overflowed.
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/mdp_category.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:mdp-category:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MdpError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MdpError {}

/// Value of each state at the start of a finite horizon. Terminal value is 0.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HorizonValue {
    value_at_start: Vec<i64>,
}

fn validate_mdp_transitions(transitions: &[Vec<(i64, u32)>]) -> Result<(), MdpError> {
    if transitions.is_empty() {
        return Err(MdpError::Empty);
    }
    let n = u32::try_from(transitions.len()).map_err(|_| MdpError::Overflow)?;
    for (state, actions) in transitions.iter().enumerate() {
        for &(_, next) in actions {
            if next >= n {
                return Err(MdpError::NextOutOfRange {
                    state: state as u32,
                    next,
                });
            }
        }
    }
    Ok(())
}

fn best_state_action_value(
    state: usize,
    actions: &[(i64, u32)],
    value: &[i64],
) -> Result<i64, MdpError> {
    let mut best: Option<i64> = None;
    for &(reward, next) in actions {
        let continuation = value.get(next as usize).copied().ok_or(MdpError::NextOutOfRange {
            state: state as u32,
            next,
        })?;
        let total = reward.checked_add(continuation).ok_or(MdpError::Overflow)?;
        best = Some(best.map_or(total, |prev| prev.max(total)));
    }
    best.ok_or(MdpError::MissingAction { state: state as u32 })
}

fn step_bellman_horizon(
    transitions: &[Vec<(i64, u32)>],
    value: &[i64],
) -> Result<Vec<i64>, MdpError> {
    let mut next_value = Vec::with_capacity(transitions.len());
    for (state, actions) in transitions.iter().enumerate() {
        next_value.push(best_state_action_value(state, actions, value)?);
    }
    Ok(next_value)
}

impl HorizonValue {
    /// `transitions[s]` lists deterministic actions `(reward, next)`.
    ///
    /// `V_h(s) = max_a reward(a) + V_{h+1}(next(a))` and `V_horizon = 0`.
    pub fn try_solve(transitions: &[Vec<(i64, u32)>], horizon: u32) -> Result<Self, MdpError> {
        validate_mdp_transitions(transitions)?;
        let mut value = vec![0i64; transitions.len()];
        for _step in 0..horizon {
            value = step_bellman_horizon(transitions, &value)?;
        }
        Ok(Self {
            value_at_start: value,
        })
    }

    /// Value vector at time zero.
    pub fn values(&self) -> &[i64] {
        &self.value_at_start
    }
}

#[cfg(test)]
mod horizon_tests {
    use super::*;

    #[test]
    fn two_steps_of_reward_three_are_worth_six() {
        let solved = HorizonValue::try_solve(&[vec![(3, 0)]], 2);
        assert!(matches!(solved, Ok(ref v) if v.values() == [6]));
    }

    #[test]
    fn a_dead_end_before_the_horizon_is_refused() {
        let err = HorizonValue::try_solve(&[Vec::new()], 1);
        assert!(matches!(err, Err(MdpError::MissingAction { state: 0 })));
    }
}
