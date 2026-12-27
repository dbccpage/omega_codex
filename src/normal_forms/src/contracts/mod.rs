//! Normal Form contract envelopes, 16 canonical terminals, authority fence,
//! quadrilateral demarcation (`CATEGORY_CONFUSION`), and catalog auditing.
//!
//! Consolidates `code/rust/core/contracts/normal_forms.rs` and the contract
//! validation rules from `code/rust/checks/normal_forms/contracts/model.rs`.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use serde::{Deserialize, Deserializer, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::path::{Path, PathBuf};

/// Supported `smplx.nf.contract.*` schema versions.
pub const SUPPORTED_SCHEMA_VERSIONS: [&str; 2] = ["smplx.nf.contract.v0", "smplx.nf.contract.v1"];

/// Exact set of 11 classical relational true normal forms
/// (`qualifies_as_true_normal_form: true`).
pub const CLASSICAL_TRUE_NF_IDS: [&str; 11] = [
    "nf.classical.1nf",
    "nf.classical.2nf",
    "nf.classical.3nf",
    "nf.classical.eknf",
    "nf.classical.bcnf",
    "nf.classical.4nf",
    "nf.classical.etnf",
    "nf.classical.rfnf",
    "nf.classical.sknf",
    "nf.classical.5nf",
    "nf.classical.6nf",
];

/// Closed 16-member canonical terminal vocabulary (`standard.yaml`).
pub const CANONICAL_TERMINAL_NAMES: [&str; 16] = [
    "Preserve",
    "Repair",
    "Invalidate",
    "Recompute",
    "Serialize",
    "Lift",
    "Escalate",
    "Unsupported",
    "ClosureFailure",
    "BudgetUnknown",
    "ConservativeInvalidate",
    "Quarantine",
    "Decompose",
    "Refuse",
    "Reject",
    "Abstain",
];

/// Authority effect tag. Deserialization strictly refuses any value other than `"None"`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize)]
pub enum AuthorityEffect {
    #[default]
    None,
}

impl<'de> Deserialize<'de> for AuthorityEffect {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        if raw == "None" {
            Ok(Self::None)
        } else {
            Err(serde::de::Error::custom(format!(
                "authority_effect must be \"None\", got {raw:?}"
            )))
        }
    }
}

/// Closed 16-member canonical terminal enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CanonicalTerminal {
    Preserve,
    Repair,
    Invalidate,
    Recompute,
    Serialize,
    Lift,
    Escalate,
    Unsupported,
    ClosureFailure,
    BudgetUnknown,
    ConservativeInvalidate,
    Quarantine,
    Decompose,
    Refuse,
    Reject,
    Abstain,
}

impl CanonicalTerminal {
    /// Parses a terminal token strictly against the closed 16-member vocabulary.
    pub fn parse(token: &str) -> Option<Self> {
        match token {
            "Preserve" => Some(Self::Preserve),
            "Repair" => Some(Self::Repair),
            "Invalidate" => Some(Self::Invalidate),
            "Recompute" => Some(Self::Recompute),
            "Serialize" => Some(Self::Serialize),
            "Lift" => Some(Self::Lift),
            "Escalate" => Some(Self::Escalate),
            "Unsupported" => Some(Self::Unsupported),
            "ClosureFailure" => Some(Self::ClosureFailure),
            "BudgetUnknown" => Some(Self::BudgetUnknown),
            "ConservativeInvalidate" => Some(Self::ConservativeInvalidate),
            "Quarantine" => Some(Self::Quarantine),
            "Decompose" => Some(Self::Decompose),
            "Refuse" => Some(Self::Refuse),
            "Reject" => Some(Self::Reject),
            "Abstain" => Some(Self::Abstain),
            _ => None,
        }
    }
}

/// Version-independent 3-part naming stem `nf.<domain>.<form>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractStem {
    pub domain: String,
    pub form: String,
}

fn is_valid_stem_token(tok: &str) -> bool {
    !tok.is_empty()
        && tok
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}

impl ContractStem {
    /// Parses a canonical 3-part stem `nf.<domain>.<form>`.
    pub fn parse(id: &str) -> Result<Self, ContractViolation> {
        let mut parts = id.split('.');
        let kind = parts.next();
        let domain = parts.next();
        let form = parts.next();
        let extra = parts.next();

        match (kind, domain, form, extra) {
            (Some("nf"), Some(d), Some(f), None)
                if is_valid_stem_token(d) && is_valid_stem_token(f) =>
            {
                Ok(Self {
                    domain: d.to_string(),
                    form: f.to_string(),
                })
            }
            _ => Err(ContractViolation::InvalidStem { id: id.to_string() }),
        }
    }
}

/// Typed violations emitted by contract validation and catalog auditing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractViolation {
    AuthorityEscalation {
        contract_id: String,
        field: &'static str,
        detail: String,
    },
    InvalidSchemaVersion {
        contract_id: String,
        schema_version: String,
    },
    InvalidStem {
        id: String,
    },
    EmptyIdentityField {
        field: &'static str,
    },
    CategoryConfusion {
        contract_id: String,
        detail: String,
    },
    UnknownCanonicalTerminal {
        contract_id: String,
        route: String,
        terminal: String,
    },
    DuplicateContractId {
        contract_id: String,
        paths: Vec<PathBuf>,
    },
    ParseError {
        path: String,
        message: String,
    },
    IoError {
        path: String,
        message: String,
    },
}

impl fmt::Display for ContractViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AuthorityEscalation {
                contract_id,
                field,
                detail,
            } => write!(f, "authority escalation in {contract_id}.{field}: {detail}"),
            Self::InvalidSchemaVersion {
                contract_id,
                schema_version,
            } => write!(
                f,
                "unsupported schema_version {schema_version:?} in {contract_id}"
            ),
            Self::InvalidStem { id } => {
                write!(
                    f,
                    "invalid contract stem {id:?}; expected nf.<domain>.<form>"
                )
            }
            Self::EmptyIdentityField { field } => {
                write!(f, "identity.{field} must not be empty")
            }
            Self::CategoryConfusion {
                contract_id,
                detail,
            } => write!(f, "CATEGORY_CONFUSION in {contract_id}: {detail}"),
            Self::UnknownCanonicalTerminal {
                contract_id,
                route,
                terminal,
            } => write!(
                f,
                "unknown canonical terminal {terminal:?} for route {route:?} in {contract_id}"
            ),
            Self::DuplicateContractId { contract_id, paths } => {
                write!(f, "duplicate contract id {contract_id} across {paths:?}")
            }
            Self::ParseError { path, message } => write!(f, "parse error in {path}: {message}"),
            Self::IoError { path, message } => write!(f, "io error in {path}: {message}"),
        }
    }
}

impl Error for ContractViolation {}

fn default_schema_version() -> String {
    "smplx.nf.contract.v0".to_string()
}

fn deserialize_authority_string<'de, D>(deserializer: D) -> Result<Option<String>, D::Error>
where
    D: Deserializer<'de>,
{
    Option::<String>::deserialize(deserializer)
}

/// Identity block of a normal-form contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalFormContractIdentity {
    #[serde(alias = "contract_id")]
    pub id: String,
    #[serde(default)]
    pub name: String,
    #[serde(default)]
    pub short_name: String,
    #[serde(default)]
    pub version: String,
    #[serde(default)]
    pub theory_status: String,
    #[serde(default)]
    pub contract_status: String,
    #[serde(default)]
    pub verification_status: String,
    #[serde(default)]
    pub family: String,
    #[serde(default)]
    pub status: String,
    #[serde(default, deserialize_with = "deserialize_authority_string")]
    pub authority_effect: Option<String>,
}

impl NormalFormContractIdentity {
    pub fn contract_id(&self) -> &str {
        &self.id
    }
}

/// Classification block of a normal-form contract.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct NormalFormClassification {
    #[serde(default, alias = "normal_form")]
    pub hierarchy_level: String,
    #[serde(default)]
    pub subject_kind: Vec<String>,
    #[serde(default)]
    pub data_posture: String,
    #[serde(default, alias = "verification_profile")]
    pub mathematical_posture: String,
}

impl NormalFormClassification {
    pub fn normal_form(&self) -> &str {
        &self.hierarchy_level
    }

    pub fn verification_profile(&self) -> &str {
        &self.mathematical_posture
    }
}

/// Quadrilateral qualification flags separating classical true NFs from extended forms.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Quadrilateral {
    #[serde(default)]
    pub qualifies_as_true_normal_form: Option<bool>,
    #[serde(default)]
    pub qualifies_as_extended_form: Option<bool>,
    #[serde(default)]
    pub schema_decidable: Option<bool>,
}

/// Optional `definition` wrapper holding a fallback `quadrilateral`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct DefinitionBlock {
    #[serde(default)]
    pub quadrilateral: Option<Quadrilateral>,
}

/// Optional `certification` block.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct CertificationBlock {
    #[serde(default)]
    pub certified_implies_authorized: Option<bool>,
}

/// Optional `authorization` block.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct AuthorizationBlock {
    #[serde(default)]
    pub authorized_by: Option<serde_json::Value>,
    #[serde(default)]
    pub certified_implies_authorized: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_authority_string")]
    pub authority_effect: Option<String>,
}

/// Normal-form contract envelope supporting both wire format and corpus JSON documents.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalFormContract {
    #[serde(default = "default_schema_version")]
    pub schema_version: String,
    #[serde(default)]
    pub contract_kind: String,
    pub identity: NormalFormContractIdentity,
    #[serde(default)]
    pub classification: NormalFormClassification,
    #[serde(default)]
    pub purpose: serde_json::Value,
    #[serde(default)]
    pub definition: Option<DefinitionBlock>,
    #[serde(default)]
    pub quadrilateral: Option<Quadrilateral>,
    #[serde(default)]
    pub certification: Option<CertificationBlock>,
    #[serde(default)]
    pub authorization: Option<AuthorizationBlock>,
    #[serde(default)]
    pub canonical_terminal_map: BTreeMap<String, String>,
    #[serde(default)]
    pub terminal_route_map: BTreeMap<String, String>,
    #[serde(default)]
    pub certified_implies_authorized: Option<bool>,
    #[serde(default)]
    pub specification_hash: String,
    #[serde(default, deserialize_with = "deserialize_authority_string")]
    pub authority_effect: Option<String>,
}

impl NormalFormContract {
    /// Returns `definition.quadrilateral` when present, falling back to top-level `quadrilateral`.
    pub fn effective_quadrilateral(&self) -> Option<&Quadrilateral> {
        self.definition
            .as_ref()
            .and_then(|d| d.quadrilateral.as_ref())
            .or(self.quadrilateral.as_ref())
    }

    /// Always returns `AuthorityEffect::None` when validated.
    pub fn authority_tag(&self) -> Result<AuthorityEffect, ContractViolation> {
        for (field, raw) in [
            ("authority_effect", self.authority_effect.as_deref()),
            (
                "identity.authority_effect",
                self.identity.authority_effect.as_deref(),
            ),
            (
                "authorization.authority_effect",
                self.authorization
                    .as_ref()
                    .and_then(|a| a.authority_effect.as_deref()),
            ),
        ] {
            if let Some(val) = raw {
                if !val.eq_ignore_ascii_case("None") {
                    return Err(ContractViolation::AuthorityEscalation {
                        contract_id: self.identity.id.clone(),
                        field,
                        detail: format!("expected \"None\", got {val:?}"),
                    });
                }
            }
        }
        Ok(AuthorityEffect::None)
    }
}

/// Validates schema version, stem, authority fences, `CATEGORY_CONFUSION`, and canonical terminals.
pub fn validate_contract(contract: &NormalFormContract) -> Result<(), Vec<ContractViolation>> {
    let mut violations = Vec::new();
    let cid = contract.identity.id.clone();

    if cid.trim().is_empty() {
        violations.push(ContractViolation::EmptyIdentityField { field: "id" });
    } else if let Err(v) = ContractStem::parse(&cid) {
        violations.push(v);
    }

    if !SUPPORTED_SCHEMA_VERSIONS.contains(&contract.schema_version.as_str()) {
        violations.push(ContractViolation::InvalidSchemaVersion {
            contract_id: cid.clone(),
            schema_version: contract.schema_version.clone(),
        });
    }

    if let Err(v) = contract.authority_tag() {
        violations.push(v);
    }

    if contract.certified_implies_authorized == Some(true) {
        violations.push(ContractViolation::AuthorityEscalation {
            contract_id: cid.clone(),
            field: "certified_implies_authorized",
            detail: "must be false or omitted".to_string(),
        });
    }

    if contract
        .certification
        .as_ref()
        .and_then(|c| c.certified_implies_authorized)
        == Some(true)
    {
        violations.push(ContractViolation::AuthorityEscalation {
            contract_id: cid.clone(),
            field: "certification.certified_implies_authorized",
            detail: "must be false or omitted".to_string(),
        });
    }

    if contract
        .authorization
        .as_ref()
        .and_then(|a| a.certified_implies_authorized)
        == Some(true)
    {
        violations.push(ContractViolation::AuthorityEscalation {
            contract_id: cid.clone(),
            field: "authorization.certified_implies_authorized",
            detail: "must be false or omitted".to_string(),
        });
    }

    if let Some(quad) = contract.effective_quadrilateral() {
        let is_classical_true_nf = CLASSICAL_TRUE_NF_IDS.contains(&cid.as_str());
        if quad.qualifies_as_true_normal_form == Some(true) && !is_classical_true_nf {
            violations.push(ContractViolation::CategoryConfusion {
                contract_id: cid.clone(),
                detail: "non-classical contract sets qualifies_as_true_normal_form = true"
                    .to_string(),
            });
        }
    }

    for (route, terminal) in contract
        .canonical_terminal_map
        .iter()
        .chain(contract.terminal_route_map.iter())
    {
        if CanonicalTerminal::parse(terminal).is_none() {
            violations.push(ContractViolation::UnknownCanonicalTerminal {
                contract_id: cid.clone(),
                route: route.clone(),
                terminal: terminal.clone(),
            });
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

/// Summary produced by auditing a directory of JSON contract copies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogAudit {
    pub files_parsed: usize,
    pub distinct_ids: BTreeSet<String>,
    pub true_nf_ids: BTreeSet<String>,
    pub extended_ids: BTreeSet<String>,
    pub duplicate_ids: BTreeMap<String, Vec<PathBuf>>,
    pub violations: Vec<ContractViolation>,
}

fn collect_json_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), ContractViolation> {
    let entries = std::fs::read_dir(dir).map_err(|e| ContractViolation::IoError {
        path: dir.display().to_string(),
        message: e.to_string(),
    })?;
    for entry in entries {
        let entry = entry.map_err(|e| ContractViolation::IoError {
            path: dir.display().to_string(),
            message: e.to_string(),
        })?;
        let path = entry.path();
        let name = entry.file_name();
        if path.is_dir() {
            if name == "_golden_nfs" {
                continue;
            }
            collect_json_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("json") {
            let fname = name.to_str().unwrap_or_default();
            if matches!(
                fname,
                "index.json"
                    | "MANIFEST.json"
                    | "nf_domain_index.json"
                    | "packaged_demo_catalog.json"
            ) {
                continue;
            }
            out.push(path);
        }
    }
    Ok(())
}

/// Reads and validates every contract JSON under `dir` (excluding `_golden_nfs/`).
pub fn audit_contracts_json_dir(dir: &Path) -> Result<CatalogAudit, ContractViolation> {
    let mut paths = Vec::new();
    collect_json_files(dir, &mut paths)?;
    paths.sort();

    let mut id_paths: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
    let mut distinct_ids = BTreeSet::new();
    let mut true_nf_ids = BTreeSet::new();
    let mut extended_ids = BTreeSet::new();
    let mut violations = Vec::new();

    for path in &paths {
        let text = std::fs::read_to_string(path).map_err(|e| ContractViolation::IoError {
            path: path.display().to_string(),
            message: e.to_string(),
        })?;
        let contract: NormalFormContract =
            serde_json::from_str(&text).map_err(|e| ContractViolation::ParseError {
                path: path.display().to_string(),
                message: e.to_string(),
            })?;

        let cid = contract.identity.id.clone();
        id_paths.entry(cid.clone()).or_default().push(path.clone());
        distinct_ids.insert(cid.clone());

        if contract
            .effective_quadrilateral()
            .and_then(|q| q.qualifies_as_true_normal_form)
            == Some(true)
        {
            true_nf_ids.insert(cid.clone());
        } else {
            extended_ids.insert(cid.clone());
        }

        if let Err(mut vs) = validate_contract(&contract) {
            violations.append(&mut vs);
        }
    }

    let duplicate_ids: BTreeMap<String, Vec<PathBuf>> = id_paths
        .into_iter()
        .filter(|(_, ps)| ps.len() > 1)
        .collect();

    Ok(CatalogAudit {
        files_parsed: paths.len(),
        distinct_ids,
        true_nf_ids,
        extended_ids,
        duplicate_ids,
        violations,
    })
}

/// Bounded admission record ported from `code/rust/core/contracts/normal_forms.rs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError {
    EmptyAdmission,
    CapacityZero,
    ExceedsCapacity {
        admitted_items: u64,
        capacity_bound: u64,
    },
}

impl BoundaryError {
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl fmt::Display for BoundaryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl Error for BoundaryError {}

impl BoundaryRecord {
    pub fn try_admit(admitted_items: u64, capacity_bound: u64) -> Result<Self, BoundaryError> {
        if capacity_bound == 0 {
            return Err(BoundaryError::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}
pub mod golden;
pub mod parser;
