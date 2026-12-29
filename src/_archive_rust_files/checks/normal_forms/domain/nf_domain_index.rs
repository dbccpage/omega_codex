//! Typed index of the ten PFP extended form contracts.
//!
//! Ports `normal_forms/domain/nf_domain_index.py`. Every contract in this
//! domain is an extended form contract that does not qualify as a true normal
//! form and confers no authorization. The index is read from the JSON copy of
//! `normal_forms/nf_domain_index.yaml` under [`crate::contracts_json_dir`].
//! Validation follows the Pydantic JSON-mode rules of the source models
//! (strict, frozen, unknown keys forbidden).

use std::collections::BTreeSet;
use std::fmt;
use std::path::Path;

use serde_json::{Map, Value};

/// The 38-character TBNF alphabet.
pub const TBNF_ALPHABET: &str = "abcdefghijklmnopqrstuvwxyz0123456789<>";

/// The canonical set of domain contract names.
pub const DOMAIN_CONTRACT_IDS: [&str; 10] = [
    "nf.experimental.qm_classical",
    "nf.pfp.pfnf",
    "nf.coda.eqnf",
    "nf.coda.gbqnf",
    "nf.compilation.cpnf",
    "nf.representation.tbnf",
    "nf.security.efnf",
    "nf.evidence.certificate",
    "nf.evidence.loss_ledger",
    "nf.logic.qanf",
];

/// True iff every character lies in the 38-character TBNF alphabet.
pub fn is_tbnf_token_string(text: &str) -> bool {
    text.chars().all(|c| TBNF_ALPHABET.contains(c))
}

/// Family column values of the domain table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum NfFamily {
    /// `coda`.
    Coda,
    /// `epistemic`.
    Epistemic,
    /// `security`.
    Security,
    /// `change`.
    Change,
    /// `compilation`.
    Compilation,
    /// `representation`.
    Representation,
    /// `evidence`.
    Evidence,
    /// `experimental`.
    Experimental,
}

impl NfFamily {
    /// Every family, in declaration order.
    pub const ALL: [NfFamily; 8] = [
        NfFamily::Coda,
        NfFamily::Epistemic,
        NfFamily::Security,
        NfFamily::Change,
        NfFamily::Compilation,
        NfFamily::Representation,
        NfFamily::Evidence,
        NfFamily::Experimental,
    ];

    /// The string value.
    pub fn as_str(self) -> &'static str {
        match self {
            NfFamily::Coda => "coda",
            NfFamily::Epistemic => "epistemic",
            NfFamily::Security => "security",
            NfFamily::Change => "change",
            NfFamily::Compilation => "compilation",
            NfFamily::Representation => "representation",
            NfFamily::Evidence => "evidence",
            NfFamily::Experimental => "experimental",
        }
    }

    /// Parse a string value.
    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|f| f.as_str() == s)
    }
}

/// An index validation failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexError {
    /// Dotted field path (empty for model-level checks).
    pub loc: String,
    /// What is wrong.
    pub msg: String,
}

impl fmt::Display for IndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.loc.is_empty() {
            f.write_str(&self.msg)
        } else {
            write!(f, "{}: {}", self.loc, self.msg)
        }
    }
}

impl std::error::Error for IndexError {}

fn fail<T>(loc: &str, msg: &str) -> Result<T, IndexError> {
    Err(IndexError { loc: loc.to_string(), msg: msg.to_string() })
}

fn object<'a>(v: &'a Value, loc: &str, allowed: &[&str]) -> Result<&'a Map<String, Value>, IndexError> {
    let Some(m) = v.as_object() else {
        return fail(loc, "Input should be a valid dictionary");
    };
    if let Some(extra) = m.keys().find(|k| !allowed.contains(&k.as_str())) {
        let at = if loc.is_empty() { extra.clone() } else { format!("{loc}.{extra}") };
        return fail(&at, "Extra inputs are not permitted");
    }
    Ok(m)
}

fn string(m: &Map<String, Value>, key: &str, loc: &str) -> Result<String, IndexError> {
    let at = format!("{loc}.{key}");
    match m.get(key) {
        None => fail(&at, "Field required"),
        Some(Value::String(s)) => Ok(s.clone()),
        Some(_) => fail(&at, "Input should be a valid string"),
    }
}

fn literal_none(m: &Map<String, Value>, key: &str, loc: &str) -> Result<(), IndexError> {
    match m.get(key) {
        None => Ok(()),
        Some(Value::String(s)) if s == "None" => Ok(()),
        Some(_) => fail(&if loc.is_empty() { key.to_string() } else { format!("{loc}.{key}") }, "Input should be 'None'"),
    }
}

/// `^nf\.[a-z]+\.[a-z_]+$`.
fn matches_nf_pattern(s: &str) -> bool {
    let parts: Vec<&str> = s.split('.').collect();
    parts.len() == 3
        && parts[0] == "nf"
        && !parts[1].is_empty()
        && parts[1].chars().all(|c| c.is_ascii_lowercase())
        && !parts[2].is_empty()
        && parts[2].chars().all(|c| c.is_ascii_lowercase() || c == '_')
}

/// One row of the domain contract table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NfIndexEntry {
    /// Contract name key.
    pub nf_id: String,
    /// Short name.
    pub short_name: String,
    /// Display name.
    pub name: String,
    /// Family.
    pub family: NfFamily,
    /// Always `Extended Form Contract`.
    pub form_category: String,
    /// Always false.
    pub qualifies_as_true_normal_form: bool,
    /// Always `None`.
    pub authority_effect: String,
}

impl NfIndexEntry {
    /// Validate one row.
    pub fn from_value(v: &Value, loc: &str) -> Result<Self, IndexError> {
        let m = object(
            v,
            loc,
            &["nf_id", "short_name", "name", "family", "form_category", "qualifies_as_true_normal_form", "authority_effect"],
        )?;
        let nf_id = string(m, "nf_id", loc)?;
        if !matches_nf_pattern(&nf_id) {
            return fail(&format!("{loc}.nf_id"), "String should match pattern '^nf\\.[a-z]+\\.[a-z_]+$'");
        }
        let short_name = string(m, "short_name", loc)?;
        if short_name.is_empty() {
            return fail(&format!("{loc}.short_name"), "String should have at least 1 character");
        }
        let name = string(m, "name", loc)?;
        if name.is_empty() {
            return fail(&format!("{loc}.name"), "String should have at least 1 character");
        }
        let family_text = string(m, "family", loc)?;
        let Some(family) = NfFamily::parse(&family_text) else {
            return fail(
                &format!("{loc}.family"),
                "Input should be 'coda', 'epistemic', 'security', 'change', 'compilation', 'representation', 'evidence' or 'experimental'",
            );
        };
        let form_category = string(m, "form_category", loc)?;
        if form_category != "Extended Form Contract" {
            return fail(&format!("{loc}.form_category"), "Input should be 'Extended Form Contract'");
        }
        let qualifies = match m.get("qualifies_as_true_normal_form") {
            Some(Value::Bool(b)) => *b,
            None => return fail(&format!("{loc}.qualifies_as_true_normal_form"), "Field required"),
            Some(_) => return fail(&format!("{loc}.qualifies_as_true_normal_form"), "Input should be a valid boolean"),
        };
        literal_none(m, "authority_effect", loc)?;
        if qualifies {
            return fail(loc, "Value error, domain contracts must declare qualifies_as_true_normal_form false");
        }
        Ok(Self {
            nf_id,
            short_name,
            name,
            family,
            form_category,
            qualifies_as_true_normal_form: false,
            authority_effect: "None".to_string(),
        })
    }
}

/// The complete domain contract index: unique names and short names, exactly the canonical set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NfDomainIndex {
    /// The rows, in file order.
    pub contracts: Vec<NfIndexEntry>,
    /// Always `None`.
    pub authority_effect: String,
}

impl NfDomainIndex {
    /// Validate a decoded index.
    pub fn from_value(v: &Value) -> Result<Self, IndexError> {
        let m = object(v, "", &["contracts", "authority_effect"])?;
        let rows = match m.get("contracts") {
            Some(Value::Array(items)) => items,
            None => return fail("contracts", "Field required"),
            Some(_) => return fail("contracts", "Input should be a valid array"),
        };
        let contracts: Vec<NfIndexEntry> = rows
            .iter()
            .enumerate()
            .map(|(i, r)| NfIndexEntry::from_value(r, &format!("contracts.{i}")))
            .collect::<Result<_, _>>()?;
        literal_none(m, "authority_effect", "")?;
        let ids: BTreeSet<&str> = contracts.iter().map(|c| c.nf_id.as_str()).collect();
        if ids.len() != contracts.len() {
            return fail("", "Value error, nf_id values must be unique");
        }
        let canonical: BTreeSet<&str> = DOMAIN_CONTRACT_IDS.into_iter().collect();
        if ids != canonical {
            return fail("", "Value error, domain index must contain the complete canonical contract set");
        }
        let shorts: BTreeSet<&str> = contracts.iter().map(|c| c.short_name.as_str()).collect();
        if shorts.len() != contracts.len() {
            return fail("", "Value error, short_name values must be unique");
        }
        Ok(Self { contracts, authority_effect: "None".to_string() })
    }

    /// Read and validate an index from a JSON file.
    pub fn from_json_file(path: &Path) -> Result<Self, IndexError> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| IndexError { loc: String::new(), msg: format!("cannot read {}: {e}", path.display()) })?;
        let v: Value = serde_json::from_str(&text)
            .map_err(|e| IndexError { loc: String::new(), msg: format!("invalid JSON in {}: {e}", path.display()) })?;
        Self::from_value(&v)
    }

    /// The domain index shipped with the contracts (`nf_domain_index.json`).
    pub fn load() -> Result<Self, IndexError> {
        Self::from_json_file(&crate::contracts_json_dir().join("nf_domain_index.json"))
    }
}
