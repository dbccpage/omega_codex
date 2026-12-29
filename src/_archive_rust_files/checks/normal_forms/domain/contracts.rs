//! Typed models of a normal-form contract and its verification receipt.
//!
//! Ports `normal_forms/domain/contracts.py` (Pydantic v2 models). Each model
//! is built from a decoded JSON value by `from_value`, applying the same
//! rules: strict strings and booleans, minimum lengths, defaults, unknown keys
//! forbidden (ignored for [`NormalFormContract`]), and lax non-negative
//! integers for the receipt counts. Errors name the field path; the Pydantic
//! error text itself is not reproduced.

use std::fmt;

use serde_json::{Map, Value};

/// A model validation failure at a field path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelError {
    /// Dotted path of the offending field.
    pub loc: String,
    /// What is wrong.
    pub msg: String,
}

impl fmt::Display for ModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.loc, self.msg)
    }
}

impl std::error::Error for ModelError {}

type ModelResult<T> = Result<T, ModelError>;

fn err<T>(loc: &str, msg: &str) -> ModelResult<T> {
    Err(ModelError { loc: loc.to_string(), msg: msg.to_string() })
}

fn path(prefix: &str, key: &str) -> String {
    if prefix.is_empty() {
        key.to_string()
    } else {
        format!("{prefix}.{key}")
    }
}

struct Fields<'a> {
    map: &'a Map<String, Value>,
    prefix: String,
}

impl<'a> Fields<'a> {
    fn new(v: &'a Value, prefix: &str, allowed: Option<&[&str]>) -> ModelResult<Self> {
        let Some(map) = v.as_object() else {
            return err(if prefix.is_empty() { "<root>" } else { prefix }, "Input should be a valid dictionary");
        };
        if let Some(allowed) = allowed {
            if let Some(extra) = map.keys().find(|k| !allowed.contains(&k.as_str())) {
                return err(&path(prefix, extra), "Extra inputs are not permitted");
            }
        }
        Ok(Self { map, prefix: prefix.to_string() })
    }

    fn loc(&self, key: &str) -> String {
        path(&self.prefix, key)
    }

    fn strict_str(&self, key: &str, default: Option<&str>, min_len: usize) -> ModelResult<String> {
        match self.map.get(key) {
            None => match default {
                Some(d) => Ok(d.to_string()),
                None => err(&self.loc(key), "Field required"),
            },
            Some(Value::String(s)) => {
                if s.chars().count() < min_len {
                    err(&self.loc(key), "String should have at least 1 character")
                } else {
                    Ok(s.clone())
                }
            }
            Some(_) => err(&self.loc(key), "Input should be a valid string"),
        }
    }

    fn optional_str(&self, key: &str) -> ModelResult<Option<String>> {
        match self.map.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::String(s)) => Ok(Some(s.clone())),
            Some(_) => err(&self.loc(key), "Input should be a valid string"),
        }
    }

    fn str_list(&self, key: &str) -> ModelResult<Vec<String>> {
        match self.map.get(key) {
            None => Ok(Vec::new()),
            Some(Value::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(i, v)| match v {
                    Value::String(s) => Ok(s.clone()),
                    _ => err(&format!("{}.{i}", self.loc(key)), "Input should be a valid string"),
                })
                .collect(),
            Some(_) => err(&self.loc(key), "Input should be a valid list"),
        }
    }

    fn strict_bool(&self, key: &str) -> ModelResult<bool> {
        match self.map.get(key) {
            Some(Value::Bool(b)) => Ok(*b),
            None => err(&self.loc(key), "Field required"),
            Some(_) => err(&self.loc(key), "Input should be a valid boolean"),
        }
    }

    /// Pydantic lax `int` with `ge=0`: ints, bools, integral floats and integer strings.
    fn lax_count(&self, key: &str) -> ModelResult<u64> {
        let loc = self.loc(key);
        let value: i128 = match self.map.get(key) {
            None => return err(&loc, "Field required"),
            Some(Value::Bool(b)) => i128::from(*b),
            Some(Value::Number(n)) => {
                if let Some(i) = n.as_i64() {
                    i128::from(i)
                } else if let Some(u) = n.as_u64() {
                    i128::from(u)
                } else {
                    let f = n.as_f64().unwrap_or(f64::NAN);
                    if f.fract() != 0.0 || !f.is_finite() {
                        return err(&loc, "Input should be a valid integer, got a number with a fractional part");
                    }
                    f as i128
                }
            }
            Some(Value::String(s)) => match s.trim().parse::<i128>() {
                Ok(i) => i,
                Err(_) => return err(&loc, "Input should be a valid integer, unable to parse string as an integer"),
            },
            Some(_) => return err(&loc, "Input should be a valid integer"),
        };
        if value < 0 {
            return err(&loc, "Input should be greater than or equal to 0");
        }
        u64::try_from(value).or_else(|_| err(&loc, "Input should be a valid integer"))
    }

    fn optional_object(&self, key: &str) -> ModelResult<Option<Map<String, Value>>> {
        match self.map.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Object(m)) => Ok(Some(m.clone())),
            Some(_) => err(&self.loc(key), "Input should be a valid dictionary"),
        }
    }

    fn optional_object_list(&self, key: &str) -> ModelResult<Option<Vec<Map<String, Value>>>> {
        match self.map.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(i, v)| match v {
                    Value::Object(m) => Ok(m.clone()),
                    _ => err(&format!("{}.{i}", self.loc(key)), "Input should be a valid dictionary"),
                })
                .collect::<ModelResult<Vec<_>>>()
                .map(Some),
            Some(_) => err(&self.loc(key), "Input should be a valid list"),
        }
    }

    fn optional_str_list(&self, key: &str) -> ModelResult<Option<Vec<String>>> {
        match self.map.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(_) => self.str_list(key).map(Some),
        }
    }

    fn text_or_mapping_list(&self, key: &str) -> ModelResult<Vec<TextOrMapping>> {
        match self.map.get(key) {
            None => Ok(Vec::new()),
            Some(Value::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(i, v)| match v {
                    Value::String(s) => Ok(TextOrMapping::Text(s.clone())),
                    Value::Object(m) => Ok(TextOrMapping::Mapping(m.clone())),
                    _ => err(&format!("{}.{i}", self.loc(key)), "Input should be a valid string or dictionary"),
                })
                .collect(),
            Some(_) => err(&self.loc(key), "Input should be a valid list"),
        }
    }
}

/// A list entry that is either a string or a mapping (`Union[StrictStr, Dict[str, Any]]`).
#[derive(Debug, Clone, PartialEq)]
pub enum TextOrMapping {
    /// A string entry.
    Text(String),
    /// A mapping entry.
    Mapping(Map<String, Value>),
}

/// The identity block of a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NFIdentity {
    /// Contract name key (JSON field `"id"`), e.g. `nf.classical.bcnf`.
    pub key: String,
    /// Display name.
    pub name: String,
    /// Short name.
    pub short_name: String,
    /// Version (default `v0`).
    pub version: String,
    /// Status (default `draft`).
    pub status: String,
    /// Family (default `coda`).
    pub family: String,
    /// Theory status (default `established`).
    pub theory_status: String,
    /// Contract status (default `draft`).
    pub contract_status: String,
    /// Verification status (default `executable`).
    pub verification_status: String,
    /// Contract this one aliases.
    pub alias_of: Option<String>,
    /// Deprecation note.
    pub deprecation_note: Option<String>,
}

impl NFIdentity {
    /// Validate an identity block (unknown keys forbidden).
    pub fn from_value(v: &Value, prefix: &str) -> ModelResult<Self> {
        let f = Fields::new(
            v,
            prefix,
            Some(&[
                "id", "name", "short_name", "version", "status", "family", "theory_status", "contract_status",
                "verification_status", "alias_of", "deprecation_note",
            ]),
        )?;
        Ok(Self {
            key: f.strict_str("id", None, 1)?,
            name: f.strict_str("name", None, 1)?,
            short_name: f.strict_str("short_name", None, 1)?,
            version: f.strict_str("version", Some("v0"), 0)?,
            status: f.strict_str("status", Some("draft"), 0)?,
            family: f.strict_str("family", Some("coda"), 0)?,
            theory_status: f.strict_str("theory_status", Some("established"), 0)?,
            contract_status: f.strict_str("contract_status", Some("draft"), 0)?,
            verification_status: f.strict_str("verification_status", Some("executable"), 0)?,
            alias_of: f.optional_str("alias_of")?,
            deprecation_note: f.optional_str("deprecation_note")?,
        })
    }
}

/// The purpose block of a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NFPurpose {
    /// The anomaly excluded.
    pub excludes_anomaly: String,
    /// The invariant preserved.
    pub preserves_invariant: String,
    /// Protected skeleton.
    pub protected_skeleton: Vec<String>,
    /// Erased structure.
    pub erased_structure: Vec<String>,
    /// Explicit non-claims.
    pub non_claims: Vec<String>,
}

impl NFPurpose {
    /// Validate a purpose block (unknown keys forbidden).
    pub fn from_value(v: &Value, prefix: &str) -> ModelResult<Self> {
        let f = Fields::new(
            v,
            prefix,
            Some(&["excludes_anomaly", "preserves_invariant", "protected_skeleton", "erased_structure", "non_claims"]),
        )?;
        Ok(Self {
            excludes_anomaly: f.strict_str("excludes_anomaly", None, 1)?,
            preserves_invariant: f.strict_str("preserves_invariant", None, 1)?,
            protected_skeleton: f.str_list("protected_skeleton")?,
            erased_structure: f.str_list("erased_structure")?,
            non_claims: f.str_list("non_claims")?,
        })
    }
}

/// The classification block of a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NFClassification {
    /// Hierarchy level (default `normal_form`).
    pub hierarchy_level: String,
    /// Subject kinds.
    pub subject_kind: Vec<String>,
    /// Data posture (default `in_transformation`).
    pub data_posture: String,
    /// Mathematical posture (default `operational`).
    pub mathematical_posture: String,
}

impl NFClassification {
    /// Validate a classification block (unknown keys forbidden).
    pub fn from_value(v: &Value, prefix: &str) -> ModelResult<Self> {
        let f = Fields::new(v, prefix, Some(&["hierarchy_level", "subject_kind", "data_posture", "mathematical_posture"]))?;
        Ok(Self {
            hierarchy_level: f.strict_str("hierarchy_level", Some("normal_form"), 0)?,
            subject_kind: f.str_list("subject_kind")?,
            data_posture: f.strict_str("data_posture", Some("in_transformation"), 0)?,
            mathematical_posture: f.strict_str("mathematical_posture", Some("operational"), 0)?,
        })
    }
}

/// A typed proof obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofObligation {
    /// Obligation name key (JSON field `"id"`).
    pub key: String,
    /// Status (default `upstream_theorem`).
    pub status: String,
    /// Reference.
    pub r#ref: String,
    /// Section.
    pub section: String,
}

impl ProofObligation {
    /// Validate a proof obligation (unknown keys forbidden).
    pub fn from_value(v: &Value, prefix: &str) -> ModelResult<Self> {
        let f = Fields::new(v, prefix, Some(&["id", "status", "ref", "section"]))?;
        Ok(Self {
            key: f.strict_str("id", None, 1)?,
            status: f.strict_str("status", Some("upstream_theorem"), 0)?,
            r#ref: f.strict_str("ref", Some(""), 0)?,
            section: f.strict_str("section", Some(""), 0)?,
        })
    }
}

/// A proof obligation entry: typed when it fits the model, else kept as given.
#[derive(Debug, Clone, PartialEq)]
pub enum ProofObligationEntry {
    /// A mapping that validates as [`ProofObligation`].
    Typed(ProofObligation),
    /// Any other mapping.
    Mapping(Map<String, Value>),
    /// A string entry.
    Text(String),
}

/// A canonical normal form contract (`normal_forms/nf.*.yaml`).
#[derive(Debug, Clone, PartialEq)]
pub struct NormalFormContract {
    /// Schema version (default `smplx.nf.contract.v0`).
    pub schema_version: String,
    /// Schema reference.
    pub schema_ref: Option<String>,
    /// Contract kind (default `normal_form_contract`).
    pub contract_kind: String,
    /// Identity.
    pub identity: NFIdentity,
    /// Classification.
    pub classification: NFClassification,
    /// Purpose.
    pub purpose: NFPurpose,
    /// Quadrilateral block.
    pub quadrilateral: Option<Map<String, Value>>,
    /// Required declarations.
    pub declarations_required: Vec<TextOrMapping>,
    /// Required evidence.
    pub evidence_required: Vec<TextOrMapping>,
    /// Validation criteria.
    pub validation_criteria: Vec<TextOrMapping>,
    /// Proof obligations.
    pub proof_obligations: Vec<ProofObligationEntry>,
    /// Terminal routes.
    pub terminal_routes: Vec<TextOrMapping>,
    /// Terminal route map.
    pub terminal_route_map: Option<Map<String, Value>>,
    /// Certification block.
    pub certification: Option<Map<String, Value>>,
    /// Authorization block.
    pub authorization: Option<Map<String, Value>>,
    /// Failure modes.
    pub failure_modes: Option<Vec<Map<String, Value>>>,
    /// Examples.
    pub examples: Option<Vec<Map<String, Value>>>,
    /// References.
    pub references: Option<Vec<String>>,
}

impl NormalFormContract {
    /// Validate a contract (unknown top-level keys are ignored).
    pub fn from_value(v: &Value) -> ModelResult<Self> {
        let f = Fields::new(v, "", None)?;
        let required = |key: &str| f.map.get(key).ok_or_else(|| ModelError { loc: key.to_string(), msg: "Field required".to_string() });
        let proof_obligations = match f.map.get("proof_obligations") {
            None => Vec::new(),
            Some(Value::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(i, item)| match item {
                    Value::String(s) => Ok(ProofObligationEntry::Text(s.clone())),
                    Value::Object(m) => Ok(match ProofObligation::from_value(item, "") {
                        Ok(p) => ProofObligationEntry::Typed(p),
                        Err(_) => ProofObligationEntry::Mapping(m.clone()),
                    }),
                    _ => err(&format!("proof_obligations.{i}"), "Input should be a valid dictionary or string"),
                })
                .collect::<ModelResult<_>>()?,
            Some(_) => return err("proof_obligations", "Input should be a valid list"),
        };
        Ok(Self {
            schema_version: f.strict_str("schema_version", Some("smplx.nf.contract.v0"), 0)?,
            schema_ref: f.optional_str("schema_ref")?,
            contract_kind: f.strict_str("contract_kind", Some("normal_form_contract"), 0)?,
            identity: NFIdentity::from_value(required("identity")?, "identity")?,
            classification: NFClassification::from_value(required("classification")?, "classification")?,
            purpose: NFPurpose::from_value(required("purpose")?, "purpose")?,
            quadrilateral: f.optional_object("quadrilateral")?,
            declarations_required: f.text_or_mapping_list("declarations_required")?,
            evidence_required: f.text_or_mapping_list("evidence_required")?,
            validation_criteria: f.text_or_mapping_list("validation_criteria")?,
            proof_obligations,
            terminal_routes: f.text_or_mapping_list("terminal_routes")?,
            terminal_route_map: f.optional_object("terminal_route_map")?,
            certification: f.optional_object("certification")?,
            authorization: f.optional_object("authorization")?,
            failure_modes: f.optional_object_list("failure_modes")?,
            examples: f.optional_object_list("examples")?,
            references: f.optional_str_list("references")?,
        })
    }
}

/// Receipt emitted when an artifact is verified against a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalFormVerificationReceipt {
    /// Contract name key.
    pub normal_form_id: String,
    /// Chase confluence held.
    pub is_confluent: bool,
    /// The artifact is in the normal form.
    pub is_in_normal_form: bool,
    /// Chase steps taken.
    pub chase_steps_count: u64,
    /// Terminal route.
    pub terminal_route: String,
    /// Defects left.
    pub defects_remaining: u64,
    /// Always `None` by default.
    pub authority_effect: String,
}

impl NormalFormVerificationReceipt {
    /// Validate a receipt (unknown keys forbidden).
    pub fn from_value(v: &Value) -> ModelResult<Self> {
        let f = Fields::new(
            v,
            "",
            Some(&[
                "normal_form_id", "is_confluent", "is_in_normal_form", "chase_steps_count", "terminal_route",
                "defects_remaining", "authority_effect",
            ]),
        )?;
        Ok(Self {
            normal_form_id: f.strict_str("normal_form_id", None, 1)?,
            is_confluent: f.strict_bool("is_confluent")?,
            is_in_normal_form: f.strict_bool("is_in_normal_form")?,
            chase_steps_count: f.lax_count("chase_steps_count")?,
            terminal_route: f.strict_str("terminal_route", None, 1)?,
            defects_remaining: f.lax_count("defects_remaining")?,
            authority_effect: f.strict_str("authority_effect", Some("None"), 0)?,
        })
    }
}
