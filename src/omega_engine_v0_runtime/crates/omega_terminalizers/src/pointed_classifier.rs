//! Pointed Obstruction Classifier & Obstruction Status Terminalizer.
//!
//! Mirrors `PointedObstructionClassifier.terminalize` in Lean 4.

use serde::{Deserialize, Serialize};
use thiserror::Error;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionStatus {
    ExactRepair,
    StabilizedSurvivor,
    OpenObstruction,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Error)]
pub enum TerminalizerRefusal {
    #[error("Inconsistent witness: phi1 = 0 with gamma2 > 0 is refused under FOC-T3")]
    InconsistentWitness,
}

/// Terminalize obstruction scores (phi, gamma) -> Result<ObstructionStatus, TerminalizerRefusal>.
///
/// FOC-T3: phi == 0 && gamma > 0 is an inconsistent witness and returns `Err(TerminalizerRefusal::InconsistentWitness)`.
/// phi == 0 && gamma == 0 -> ExactRepair
/// gamma == 0 (and phi > 0) -> StabilizedSurvivor
/// else (phi > 0 && gamma > 0) -> OpenObstruction
pub fn terminalize(phi: u64, gamma: u64) -> Result<ObstructionStatus, TerminalizerRefusal> {
    PointedObstructionClassifier::terminalize(phi, gamma)
}

/// Pointed obstruction classifier engine.
pub struct PointedObstructionClassifier;

impl PointedObstructionClassifier {
    /// Terminalize obstruction scores (phi, gamma) -> Result<ObstructionStatus, TerminalizerRefusal>.
    pub fn terminalize(phi: u64, gamma: u64) -> Result<ObstructionStatus, TerminalizerRefusal> {
        if phi == 0 {
            if gamma > 0 {
                Err(TerminalizerRefusal::InconsistentWitness)
            } else {
                Ok(ObstructionStatus::ExactRepair)
            }
        } else if gamma == 0 {
            Ok(ObstructionStatus::StabilizedSurvivor)
        } else {
            Ok(ObstructionStatus::OpenObstruction)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObstructionLawError {
    InconsistentWitness,
    MassOverflow,
    Partition,
}

impl std::fmt::Display for ObstructionLawError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InconsistentWitness => write!(formatter, "phi = 0 and gamma > 0 is refused under FOC-T3"),
            Self::MassOverflow => write!(formatter, "obstruction mass overflowed u64"),
            Self::Partition => write!(formatter, "obstruction scores do not occupy one status cell"),
        }
    }
}

impl std::error::Error for ObstructionLawError {}

fn check_additive_status_closure(
    status_left: ObstructionStatus,
    status_right: ObstructionStatus,
    status: ObstructionStatus,
) -> Result<(), ObstructionLawError> {
    if status_left == status_right
        && matches!(
            status_left,
            ObstructionStatus::ExactRepair | ObstructionStatus::StabilizedSurvivor
        )
        && status != status_left
    {
        return Err(ObstructionLawError::Partition);
    }
    Ok(())
}

/// The four FOC-T3 cells partition `N × N`, and obstruction mass adds.
pub fn add_obstructions(
    phi_left: u64,
    gamma_left: u64,
    phi_right: u64,
    gamma_right: u64,
) -> Result<(u64, u64, ObstructionStatus), ObstructionLawError> {
    let status_left = classify_mass(phi_left, gamma_left)?;
    let status_right = classify_mass(phi_right, gamma_right)?;
    let phi = phi_left
        .checked_add(phi_right)
        .ok_or(ObstructionLawError::MassOverflow)?;
    let gamma = gamma_left
        .checked_add(gamma_right)
        .ok_or(ObstructionLawError::MassOverflow)?;
    let status = classify_mass(phi, gamma)?;
    check_additive_status_closure(status_left, status_right, status)?;
    Ok((phi, gamma, status))
}

fn compute_partition_cells(phi: u64, gamma: u64, mass: u64) -> (bool, bool, bool, bool) {
    let exact = phi == 0 && gamma == 0 && mass == 0;
    let inconsistent = phi == 0 && gamma > 0 && gamma == mass;
    let stabilized = gamma == 0 && phi > 0 && phi == mass;
    let open = phi > 0 && gamma > 0;
    (exact, inconsistent, stabilized, open)
}

fn classify_mass(phi: u64, gamma: u64) -> Result<ObstructionStatus, ObstructionLawError> {
    let mass = phi
        .checked_add(gamma)
        .ok_or(ObstructionLawError::MassOverflow)?;
    let status = PointedObstructionClassifier::terminalize(phi, gamma)
        .map_err(|_| ObstructionLawError::InconsistentWitness)?;
    let (exact, inconsistent, stabilized, open) = compute_partition_cells(phi, gamma, mass);
    let cells = [exact, inconsistent, stabilized, open]
        .into_iter()
        .filter(|cell| *cell)
        .count();
    let agrees = match status {
        ObstructionStatus::ExactRepair => exact,
        ObstructionStatus::StabilizedSurvivor => stabilized,
        ObstructionStatus::OpenObstruction => open,
    };
    if cells != 1 || !agrees {
        return Err(ObstructionLawError::Partition);
    }
    Ok(status)
}

// Origin: omega_engine/crates_rs/omega_terminalizers/src/pointed_classifier.rs
// Claim: urn:omega:crates_rs:omega-terminalizers:pointed-classifier:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod law_tests {
    use super::*;

    fn taken(
        result: Result<(u64, u64, ObstructionStatus), ObstructionLawError>,
    ) -> (u64, u64, ObstructionStatus) {
        result.map_or_else(|_| loop { assert!(false); }, |value| value)
    }

    #[test]
    fn stabilized_masses_add() {
        let (phi, gamma, status) = taken(add_obstructions(3, 0, 4, 0));
        assert_eq!((phi, gamma, status), (7, 0, ObstructionStatus::StabilizedSurvivor));
    }

    #[test]
    fn an_inconsistent_witness_stays_refused() {
        assert!(matches!(
            add_obstructions(0, 5, 1, 0),
            Err(ObstructionLawError::InconsistentWitness)
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_repair() {
        assert_eq!(
            PointedObstructionClassifier::terminalize(0, 0),
            Ok(ObstructionStatus::ExactRepair)
        );
    }

    #[test]
    fn test_inconsistent_witness_foc_t3_refused() {
        assert_eq!(
            PointedObstructionClassifier::terminalize(0, 5),
            Err(TerminalizerRefusal::InconsistentWitness)
        );
    }

    #[test]
    fn test_stabilized_survivor() {
        assert_eq!(
            PointedObstructionClassifier::terminalize(3, 0),
            Ok(ObstructionStatus::StabilizedSurvivor)
        );
    }

    #[test]
    fn test_open_obstruction() {
        assert_eq!(
            PointedObstructionClassifier::terminalize(4, 2),
            Ok(ObstructionStatus::OpenObstruction)
        );
    }
}
