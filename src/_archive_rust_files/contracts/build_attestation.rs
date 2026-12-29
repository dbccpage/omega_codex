//! Build attestation (ticket EXE-03, plan `engine_core/contract_triangle.md`).
//!
//! `attestation.v1` binds the bytes of one built executable to the evidence
//! manifest (EC-16b) it was built against, with the toolchain line, target,
//! features and profile. It is written beside the binary, never inside it, as
//! `<binary>.attestation.v1.json`. At start the host hashes its own executable
//! and compares (`omega_symbol_game::context::attestation`).
//!
//! It binds bytes to bytes. It trusts the OS loader and the file the host
//! hashes, and says nothing about whether the manifest's evidence is right.
//! AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use crate::evidence_manifest::sha256_hex;
use std::path::{Path, PathBuf};

pub const SCHEMA: &str = "omega.build_attestation.v1";
/// The sidecar file name is the executable's file name plus this suffix.
pub const SIDECAR_SUFFIX: &str = ".attestation.v1.json";

/// Fields in alphabetical order, so serde writes sorted keys whatever
/// serde_json features the workspace unifies.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BuildAttestation {
    pub executable_sha256: String,
    pub features: Vec<String>,
    pub manifest_sha256: String,
    pub profile: String,
    pub rustc_vv: String,
    pub schema: String,
    pub target: String,
}

/// Why an executable is not bound to an attestation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unbound {
    /// No sidecar beside the executable.
    AttestationMissing,
    /// The sidecar is not a well-formed `attestation.v1`.
    AttestationMalformed(String),
    /// The executable's bytes differ from the attested digest.
    ExecutableMismatch { attested: String, observed: String },
    /// The executable could not be read.
    ExecutableUnreadable(String),
}

impl Unbound {
    pub fn code(&self) -> &'static str {
        match self {
            Self::AttestationMissing => "BUILD_ATTESTATION_MISSING",
            Self::AttestationMalformed(_) => "BUILD_ATTESTATION_MALFORMED",
            Self::ExecutableMismatch { .. } => "BUILD_EXECUTABLE_MISMATCH",
            Self::ExecutableUnreadable(_) => "BUILD_EXECUTABLE_UNREADABLE",
        }
    }
}

/// The result of comparing an executable with its sidecar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildEvidence {
    /// The executable is the attested one. `attestation_sha256` is the digest
    /// of the sidecar bytes; `manifest_sha256` is the manifest it names;
    /// `executable_sha256` is the executable's own digest (the DX9 pin).
    Bound {
        attestation_sha256: String,
        manifest_sha256: String,
        executable_sha256: String,
    },
    Unbound(Unbound),
}

pub fn sha256_ref(bytes: &[u8]) -> String {
    format!("sha256:{}", sha256_hex(bytes))
}

fn is_sha256_ref(text: &str) -> bool {
    text.len() == 71
        && text.starts_with("sha256:")
        && text.as_bytes()[7..].iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn sidecar_path(executable: &Path) -> PathBuf {
    let mut name = executable.file_name().map(|n| n.to_os_string()).unwrap_or_default();
    name.push(SIDECAR_SUFFIX);
    executable.with_file_name(name)
}

impl BuildAttestation {
    /// Canonical bytes: sorted keys (field order), no whitespace, LF end.
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut bytes = serde_json::to_vec(self).map_err(|e| e.to_string())?;
        bytes.push(b'\n');
        Ok(bytes)
    }

    /// Strict read: known fields only, the schema, two digest references,
    /// nonempty toolchain, target and profile, and bytes equal to their own
    /// canonical form.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let value: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if value.schema != SCHEMA {
            return Err(format!("schema is not {SCHEMA}"));
        }
        if !is_sha256_ref(&value.executable_sha256) || !is_sha256_ref(&value.manifest_sha256) {
            return Err("digests must be sha256:<64 lowercase hex>".into());
        }
        if value.rustc_vv.trim().is_empty() || value.target.is_empty() || value.profile.is_empty() {
            return Err("rustc_vv, target and profile are required".into());
        }
        if value.to_bytes()? != bytes {
            return Err("attestation bytes are not canonical".into());
        }
        Ok(value)
    }
}

/// Write the sidecar for `executable`. The manifest is read and hashed here,
/// so the attestation names the bytes that were present at build time.
pub fn write_sidecar(
    executable: &Path,
    manifest: &Path,
    rustc_vv: &str,
    target: &str,
    features: Vec<String>,
    profile: &str,
) -> Result<BuildAttestation, String> {
    let exe = std::fs::read(executable).map_err(|e| format!("{}: {e}", executable.display()))?;
    let manifest_bytes = std::fs::read(manifest).map_err(|e| format!("{}: {e}", manifest.display()))?;
    let mut features = features;
    features.sort();
    features.dedup();
    let attestation = BuildAttestation {
        executable_sha256: sha256_ref(&exe),
        features,
        manifest_sha256: sha256_ref(&manifest_bytes),
        profile: profile.to_owned(),
        rustc_vv: rustc_vv.to_owned(),
        schema: SCHEMA.to_owned(),
        target: target.to_owned(),
    };
    let bytes = attestation.to_bytes()?;
    BuildAttestation::from_bytes(&bytes)?;
    let path = sidecar_path(executable);
    std::fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(attestation)
}

/// Hash `executable` and compare it with its sidecar.
pub fn check(executable: &Path) -> BuildEvidence {
    let sidecar = match std::fs::read(sidecar_path(executable)) {
        Ok(bytes) => bytes,
        Err(_) => return BuildEvidence::Unbound(Unbound::AttestationMissing),
    };
    let attestation = match BuildAttestation::from_bytes(&sidecar) {
        Ok(a) => a,
        Err(e) => return BuildEvidence::Unbound(Unbound::AttestationMalformed(e)),
    };
    let observed = match std::fs::read(executable) {
        Ok(bytes) => sha256_ref(&bytes),
        Err(e) => return BuildEvidence::Unbound(Unbound::ExecutableUnreadable(e.to_string())),
    };
    if observed != attestation.executable_sha256 {
        return BuildEvidence::Unbound(Unbound::ExecutableMismatch {
            attested: attestation.executable_sha256,
            observed,
        });
    }
    BuildEvidence::Bound {
        attestation_sha256: sha256_ref(&sidecar),
        manifest_sha256: attestation.manifest_sha256,
        executable_sha256: observed,
    }
}
