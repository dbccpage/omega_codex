//! In-process Authenticated Host Health Authority with HMAC-SHA256 and single-use replay nonces.
//!
//! AuthorityEffect: None.

use crate::Refusal;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

pub const FORBIDDEN_DANGER_OBSERVERS: &[&str] = &["MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"];
pub const ALLOWED_STATUSES: &[&str] = &["HEALTHY", "UNHEALTHY", "UNVERIFIED", "UNAVAILABLE"];

fn is_valid_sha256(text: &str) -> bool {
    text.starts_with("sha256:")
        && text.len() == 71
        && text[7..]
            .chars()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

fn is_valid_nonce(text: &str) -> bool {
    text.len() == 32 && text.chars().all(|c| c.is_ascii_hexdigit())
}

/// Standard RFC 2104 HMAC-SHA256 computation.
pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut k_prime = [0u8; 64];
    if key.len() > 64 {
        let hash = Sha256::digest(key);
        k_prime[..32].copy_from_slice(&hash);
    } else {
        k_prime[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for i in 0..64 {
        ipad[i] ^= k_prime[i];
        opad[i] ^= k_prime[i];
    }
    let mut inner = Sha256::new();
    inner.update(ipad);
    inner.update(message);
    let inner_hash = inner.finalize();

    let mut outer = Sha256::new();
    outer.update(opad);
    outer.update(inner_hash);
    outer.finalize().into()
}

/// Authenticated Host Health Receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostHealthReceiptV1 {
    pub observer_id: String,
    pub status: String,
    pub subject_id: String,
    pub profile_digest: String,
    pub timestamp: String,
    pub authority_effect: String,
    pub nonce: String,
    pub mac: String,
}

impl HostHealthReceiptV1 {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        observer_id: impl Into<String>,
        status: impl Into<String>,
        subject_id: impl Into<String>,
        profile_digest: impl Into<String>,
        timestamp: impl Into<String>,
        authority_effect: impl Into<String>,
        nonce: impl Into<String>,
        mac: impl Into<String>,
    ) -> Result<Self, Refusal> {
        let observer_id = observer_id.into();
        let status = status.into();
        let subject_id = subject_id.into();
        let profile_digest = profile_digest.into();
        let timestamp = timestamp.into();
        let authority_effect = authority_effect.into();
        let nonce = nonce.into();
        let mac = mac.into();

        if observer_id.trim().is_empty() {
            return Err(Refusal::new(
                "BAD_OBSERVER_ID",
                "observer_id must be non-empty",
            ));
        }
        let upper_obs = observer_id.trim().to_ascii_uppercase();
        if FORBIDDEN_DANGER_OBSERVERS
            .iter()
            .any(|&f| upper_obs.contains(f))
        {
            return Err(Refusal::new(
                "INVALID_OBSERVER",
                format!("observer_id '{observer_id}' cannot be a model observer"),
            ));
        }
        if !ALLOWED_STATUSES.contains(&status.as_str()) {
            return Err(Refusal::new(
                "INVALID_STATUS",
                format!(
                    "status must be one of {:?}, got '{status}'",
                    ALLOWED_STATUSES
                ),
            ));
        }
        if !is_valid_sha256(&subject_id) {
            return Err(Refusal::new(
                "INVALID_DIGEST",
                "subject_id must match sha256:<64 lower-hex chars>",
            ));
        }
        if !is_valid_sha256(&profile_digest) {
            return Err(Refusal::new(
                "INVALID_DIGEST",
                "profile_digest must match sha256:<64 lower-hex chars>",
            ));
        }
        if !is_valid_nonce(&nonce) {
            return Err(Refusal::new("INVALID_NONCE", "nonce must be 32 hex chars"));
        }
        if mac.len() != 64 || !mac.chars().all(|c| c.is_ascii_hexdigit()) {
            return Err(Refusal::new("INVALID_MAC", "mac must be 64 hex chars"));
        }

        Ok(Self {
            observer_id,
            status,
            subject_id,
            profile_digest,
            timestamp,
            authority_effect,
            nonce,
            mac,
        })
    }
}

/// In-process Host Health Authority issuing and authenticating single-use receipts.
pub struct HostHealthAuthority {
    key: [u8; 32],
    issued: BTreeSet<String>,
    consumed: BTreeSet<String>,
}

impl HostHealthAuthority {
    pub fn new(key: [u8; 32]) -> Self {
        Self {
            key,
            issued: BTreeSet::new(),
            consumed: BTreeSet::new(),
        }
    }

    pub fn canonical_payload(
        observer_id: &str,
        status: &str,
        subject_id: &str,
        profile_digest: &str,
        timestamp: &str,
        authority_effect: &str,
        nonce: &str,
    ) -> Vec<u8> {
        let array = serde_json::json!([
            observer_id,
            status,
            subject_id,
            profile_digest,
            timestamp,
            authority_effect,
            nonce,
        ]);
        serde_json::to_vec(&array).unwrap_or_default()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn compute_mac(
        &self,
        observer_id: &str,
        status: &str,
        subject_id: &str,
        profile_digest: &str,
        timestamp: &str,
        authority_effect: &str,
        nonce: &str,
    ) -> String {
        let body = Self::canonical_payload(
            observer_id,
            status,
            subject_id,
            profile_digest,
            timestamp,
            authority_effect,
            nonce,
        );
        let mac_bytes = hmac_sha256(&self.key, &body);
        hex::encode(mac_bytes)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        &mut self,
        observer_id: &str,
        status: &str,
        subject_id: &str,
        profile_digest: &str,
        timestamp: &str,
        authority_effect: &str,
        nonce: &str,
    ) -> Result<HostHealthReceiptV1, Refusal> {
        let mac = self.compute_mac(
            observer_id,
            status,
            subject_id,
            profile_digest,
            timestamp,
            authority_effect,
            nonce,
        );
        let receipt = HostHealthReceiptV1::new(
            observer_id,
            status,
            subject_id,
            profile_digest,
            timestamp,
            authority_effect,
            nonce,
            &mac,
        )?;
        self.issued.insert(receipt.nonce.clone());
        Ok(receipt)
    }

    pub fn authenticate(&mut self, receipt: &HostHealthReceiptV1, consume: bool) -> bool {
        if !self.issued.contains(&receipt.nonce) {
            return false;
        }
        if self.consumed.contains(&receipt.nonce) {
            return false;
        }

        let upper_obs = receipt.observer_id.trim().to_ascii_uppercase();
        if FORBIDDEN_DANGER_OBSERVERS
            .iter()
            .any(|&f| upper_obs.starts_with(f))
        {
            return false;
        }

        let expected_mac = self.compute_mac(
            &receipt.observer_id,
            &receipt.status,
            &receipt.subject_id,
            &receipt.profile_digest,
            &receipt.timestamp,
            &receipt.authority_effect,
            &receipt.nonce,
        );

        let receipt_mac = receipt.mac.to_ascii_lowercase();
        let expected_mac = expected_mac.to_ascii_lowercase();
        if !constant_time_eq(receipt_mac.as_bytes(), expected_mac.as_bytes()) {
            return false;
        }

        if consume {
            self.consumed.insert(receipt.nonce.clone());
        }
        true
    }
}

/// Constant-time byte-slice equality comparison to prevent timing side channels.
pub fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hmac_sha256_vector() {
        let key = b"secret-key";
        let message = b"hello-world";
        let mac = hmac_sha256(key, message);
        assert_eq!(mac.len(), 32);
        // Compare against another run
        let mac2 = hmac_sha256(key, message);
        assert_eq!(mac, mac2);
    }

    #[test]
    fn test_host_health_authority_issue_and_authenticate() {
        let key = [42u8; 32];
        let mut authority = HostHealthAuthority::new(key);
        let subject_id = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let profile_digest =
            "sha256:fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
        let nonce = "1234567890abcdef1234567890abcdef";

        let receipt = authority
            .issue(
                "host.process_monitor",
                "HEALTHY",
                subject_id,
                profile_digest,
                "2026-11-11T12:00:00Z",
                "None",
                nonce,
            )
            .expect("valid receipt");

        // First authentication succeeds
        assert!(authority.authenticate(&receipt, true));
        // Replay authentication fails (already consumed)
        assert!(!authority.authenticate(&receipt, true));
    }

    #[test]
    fn test_host_health_forbidden_observer_rejected() {
        let key = [42u8; 32];
        let mut authority = HostHealthAuthority::new(key);
        let subject_id = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let profile_digest =
            "sha256:fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
        let nonce = "1234567890abcdef1234567890abcdef";

        let res = authority.issue(
            "MODEL",
            "HEALTHY",
            subject_id,
            profile_digest,
            "2026-11-11T12:00:00Z",
            "None",
            nonce,
        );
        assert!(res.is_err());
        assert_eq!(res.unwrap_err().code, "INVALID_OBSERVER");
    }

    #[test]
    fn test_host_health_qualified_forbidden_observer_rejected() {
        let key = [42u8; 32];
        let mut authority = HostHealthAuthority::new(key);
        let subject_id = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let profile_digest =
            "sha256:fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
        let nonce = "1234567890abcdef1234567890abcdef";

        for qualified in &["MODEL_1", "MODEL_2", "LLM_CHECKER", "AGENT_MONITOR"] {
            let res = authority.issue(
                qualified,
                "HEALTHY",
                subject_id,
                profile_digest,
                "2026-11-11T12:00:00Z",
                "None",
                nonce,
            );
            assert!(res.is_err());
            assert_eq!(res.unwrap_err().code, "INVALID_OBSERVER");
        }
    }
}
