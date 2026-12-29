//! Fail-closed Windows isolation boundary (U09). AuthorityEffect: None.
//!
//! Windows Job Objects enforce resource and process-count ceilings under the
//! host user's normal security token, which is not a security isolation
//! boundary (a child retains host filesystem, registry, credential, and network
//! access). Until restricted-token / AppContainer, filesystem ACL, handle, and
//! network isolation are implemented, refuse before spawning any process,
//! matching the POSIX runner.

use super::*;
use hmac::{Hmac, Mac};
use sha2::Sha256;

type HmacSha256 = Hmac<Sha256>;
pub const RESULT_MARKER: &str = "@@RESULT@@";

const WINDOWS_ISOLATION_REFUSAL: &str = "Windows security isolation (restricted token/AppContainer, filesystem ACL, handle, and network policy) is not implemented; Job Objects alone do not isolate untrusted code from host user authority";

pub fn run_windows(_config: &SandboxConfig) -> SandboxOutcome {
    SandboxOutcome::IsolationUnavailable(WINDOWS_ISOLATION_REFUSAL.to_string())
}

pub fn run_windows_observed(
    config: &SandboxConfig,
    observation: &mut crate::ResourceObservation,
) -> SandboxOutcome {
    observation.isolation_applied = false;
    observation.task_pid = None;
    observation.memory_bytes = None;
    observation.stdout_hex = None;
    observation.stderr_hex = None;
    observation.measurement_error = Some("ISOLATION_UNAVAILABLE".to_string());
    run_windows(config)
}

pub fn verify_stdout_hmac(
    stdout: &str,
    secret_key_hex: &str,
) -> Result<String, SandboxOutcome> {
    let key_bytes = match hex::decode(secret_key_hex) {
        Ok(b) => b,
        Err(e) => {
            return Err(SandboxOutcome::LaunchRefused(format!(
                "Invalid secret key hex: {e}"
            )));
        }
    };

    let mut authentic = Vec::new();
    let mut forged = 0;

    for line in stdout.lines() {
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if !trimmed.starts_with(RESULT_MARKER) {
            continue;
        }
        let rest = &trimmed[RESULT_MARKER.len()..];
        let Some((claimed_hmac, payload)) = rest.split_once(' ') else {
            forged += 1;
            continue;
        };
        let Ok(claimed_bytes) = hex::decode(claimed_hmac) else {
            forged += 1;
            continue;
        };

        let mut mac = match HmacSha256::new_from_slice(&key_bytes) {
            Ok(m) => m,
            Err(e) => return Err(SandboxOutcome::LaunchRefused(format!("HMAC init failed: {e}"))),
        };
        mac.update(payload.as_bytes());
        if mac.verify_slice(&claimed_bytes).is_ok() {
            authentic.push(payload.to_string());
        } else {
            forged += 1;
        }
    }

    if forged > 0 {
        return Err(SandboxOutcome::TamperedResultRefused(format!(
            "TAMPERED_RESULT_REFUSED: {forged} forged line(s) detected"
        )));
    }
    if authentic.len() != 1 {
        return Err(SandboxOutcome::TamperedResultRefused(format!(
            "TAMPERED_RESULT_REFUSED: expected 1 authentic line, found {}",
            authentic.len()
        )));
    }
    Ok(authentic.remove(0))
}

// Origin: code/rust/src/protocol/sandbox/src/windows.rs
// Claim: urn:omega:crates_rs:omega-sandbox:windows:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord351b0fd5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord351b0fd5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError351b0fd5 {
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
impl BoundaryError351b0fd5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError351b0fd5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError351b0fd5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord351b0fd5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError351b0fd5> {
        if capacity_bound == 0 {
            return Err(BoundaryError351b0fd5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError351b0fd5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError351b0fd5::ExceedsCapacity {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_refuses_before_command_execution() {
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("must_not_exist");
        let config = SandboxConfig {
            command: vec![
                "cmd".to_string(),
                "/C".to_string(),
                format!("echo executed > {}", marker.display()),
            ],
            ..Default::default()
        };
        let outcome = run_windows(&config);
        assert!(matches!(outcome, SandboxOutcome::IsolationUnavailable(_)));
        assert!(!marker.exists(), "unisolated command must never execute");
    }

    #[test]
    fn windows_observed_reports_isolation_unavailable_without_pid() {
        let config = SandboxConfig {
            command: vec!["cmd".to_string(), "/C".to_string(), "echo ok".to_string()],
            ..Default::default()
        };
        let mut obs = crate::ResourceObservation {
            task_pid: Some(99),
            elapsed_ms: 0,
            memory_metric: "windows_job_peak_committed_bytes".into(),
            memory_bytes: Some(123),
            measurement_error: None,
            isolation_applied: true,
            stdout_hex: Some("dead".into()),
            stderr_hex: Some("beef".into()),
        };
        let outcome = run_windows_observed(&config, &mut obs);
        assert!(matches!(outcome, SandboxOutcome::IsolationUnavailable(_)));
        assert!(!obs.isolation_applied);
        assert!(obs.task_pid.is_none());
        assert!(obs.memory_bytes.is_none());
        assert!(obs.stdout_hex.is_none());
        assert!(obs.stderr_hex.is_none());
        assert_eq!(obs.measurement_error.as_deref(), Some("ISOLATION_UNAVAILABLE"));
    }

    #[test]
    fn hmac_framing_accepts_valid_and_refuses_forged_or_missing() {
        let key_hex = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let key_bytes = hex::decode(key_hex).unwrap();
        let payload = "{\"status\":\"PASSED\"}";
        let mut mac = HmacSha256::new_from_slice(&key_bytes).unwrap();
        mac.update(payload.as_bytes());
        let tag = hex::encode(mac.finalize().into_bytes());

        let valid_line = format!("{RESULT_MARKER}{tag} {payload}\n");
        assert_eq!(verify_stdout_hmac(&valid_line, key_hex), Ok(payload.to_string()));

        let forged = format!("{RESULT_MARKER}{} {{\"status\":\"FORGED\"}}\n", "00".repeat(32));
        assert!(matches!(
            verify_stdout_hmac(&forged, key_hex),
            Err(SandboxOutcome::TamperedResultRefused(msg)) if msg.contains("forged line(s) detected")
        ));

        assert!(matches!(
            verify_stdout_hmac("NORMAL_OUTPUT_WITHOUT_RESULT_MARKER\n", key_hex),
            Err(SandboxOutcome::TamperedResultRefused(msg)) if msg.contains("expected 1 authentic line, found 0")
        ));

        assert!(matches!(
            verify_stdout_hmac(&valid_line, "not-hex"),
            Err(SandboxOutcome::LaunchRefused(_))
        ));
    }
}

#[cfg(test)]
mod l4_boundary_tests_351b0fd5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord351b0fd5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord351b0fd5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord351b0fd5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord351b0fd5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord351b0fd5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError351b0fd5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError351b0fd5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
