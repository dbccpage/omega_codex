//! Schema for normal-form contracts and the contract meta-schema.
//!
//! Ports `normal_forms/_golden_nfs/normal_form_contract_schema.py`:
//! `NormalFormContract` (an individual `smplx.nf.contract.v0` / `v1` document)
//! and `NormalFormContractMetaSchema` (`smplx.nf.contract_schema.v1`).
//!
//! AuthorityEffect: None.

use std::path::Path;

use super::lax::*;
use super::{finish, load_file, GoldenError, CANONICAL_TERMINALS};
use crate::contracts::pyvalue::{py_strip, PyDict, PyValue};

/// `ContractKind`.
pub const CONTRACT_KINDS: [&str; 7] = [
    "normal_form_contract",
    "genesis_contract",
    "bridge_contract",
    "form_contract",
    "transformation_contract",
    "authority_contract",
    "evidence_contract",
];

/// `ContractFamily`.
pub const CONTRACT_FAMILIES: [&str; 26] = [
    "genesis",
    "bridge",
    "shape",
    "change",
    "evidence",
    "epistemic",
    "motion",
    "relativistic",
    "representation",
    "transport",
    "compilation",
    "authority",
    "experimental",
    "derivation",
    "topology",
    "physics",
    "recursion",
    "query",
    "runtime",
    "security",
    "classical",
    "coda",
    "fsp",
    "cochain",
    "cohomology",
    "logic",
];

/// `HierarchyLevel`.
pub const HIERARCHY_LEVELS: [&str; 8] = [
    "genesis_form",
    "bridge_form",
    "form",
    "normal_form",
    "certified_normal_form",
    "authorized_normal_form",
    "transformation_contract",
    "authority_contract",
];

const STATUSES: [&str; 3] = ["draft", "active", "deprecated"];

/// `ContractIdentity` (extra keys allowed and kept).
#[derive(Clone, Debug, PartialEq)]
pub struct ContractIdentity {
    pub id: String,
    pub name: String,
    pub short_name: String,
    pub version: String,
    pub theory_status: Option<String>,
    pub contract_status: Option<String>,
    pub status: Option<String>,
    pub verification_status: Option<String>,
    pub family: String,
    pub extra: PyDict,
}

impl ContractIdentity {
    const FIELDS: [&'static str; 9] = [
        "id",
        "name",
        "short_name",
        "version",
        "theory_status",
        "contract_status",
        "status",
        "verification_status",
        "family",
    ];

    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let id = required(d, "id", loc, is, read_str);
        let name = required(d, "name", loc, is, read_str);
        let short_name = required(d, "short_name", loc, is, read_str);
        let version = required(d, "version", loc, is, read_str);
        let theory_status = optional(d, "theory_status", loc, is, |v, l, i| {
            read_literal(v, &["established", "proposed", "experimental"], l, i)
        });
        let contract_status = optional(d, "contract_status", loc, is, |v, l, i| read_literal(v, &STATUSES, l, i));
        let status = optional(d, "status", loc, is, |v, l, i| read_literal(v, &STATUSES, l, i));
        let verification_status = optional(d, "verification_status", loc, is, |v, l, i| {
            read_literal(v, &["absent", "executable", "machine_checked"], l, i)
        });
        let family = required(d, "family", loc, is, |v, l, i| read_literal(v, &CONTRACT_FAMILIES, l, i));
        Some(ContractIdentity {
            id: id?,
            name: name?,
            short_name: short_name?,
            version: version?,
            theory_status: theory_status?,
            contract_status: contract_status?,
            status: status?,
            verification_status: verification_status?,
            family: family?,
            extra: extra_of(d, &Self::FIELDS),
        })
    }
}

/// `ContractClassification`.
#[derive(Clone, Debug, PartialEq)]
pub struct ContractClassification {
    pub hierarchy_level: String,
    pub subject_kind: Vec<String>,
    pub data_posture: String,
    pub mathematical_posture: String,
    pub extra: PyDict,
}

impl ContractClassification {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let hierarchy_level =
            required(d, "hierarchy_level", loc, is, |v, l, i| read_literal(v, &HIERARCHY_LEVELS, l, i));
        let subject_kind = required(d, "subject_kind", loc, is, read_str_list);
        let data_posture = required(d, "data_posture", loc, is, |v, l, i| {
            read_literal(v, &["at_rest", "in_motion", "in_transformation"], l, i)
        });
        let mathematical_posture = required(d, "mathematical_posture", loc, is, |v, l, i| {
            read_literal(v, &["operational", "formal_algebraic", "verified_mechanized"], l, i)
        });
        Some(ContractClassification {
            hierarchy_level: hierarchy_level?,
            subject_kind: subject_kind?,
            data_posture: data_posture?,
            mathematical_posture: mathematical_posture?,
            extra: extra_of(d, &["hierarchy_level", "subject_kind", "data_posture", "mathematical_posture"]),
        })
    }
}

/// `ContractPurpose`.
#[derive(Clone, Debug, PartialEq)]
pub struct ContractPurpose {
    pub excludes_anomaly: String,
    pub preserves_invariant: String,
    pub protected_skeleton: Vec<String>,
    pub erased_structure: Vec<String>,
    pub non_claims: Vec<String>,
    pub extra: PyDict,
}

impl ContractPurpose {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let excludes_anomaly = required(d, "excludes_anomaly", loc, is, read_str);
        let preserves_invariant = required(d, "preserves_invariant", loc, is, read_str);
        let protected_skeleton = with_default(d, "protected_skeleton", loc, is, Vec::new, read_str_list);
        let erased_structure = with_default(d, "erased_structure", loc, is, Vec::new, read_str_list);
        let non_claims = with_default(d, "non_claims", loc, is, Vec::new, read_str_list);
        Some(ContractPurpose {
            excludes_anomaly: excludes_anomaly?,
            preserves_invariant: preserves_invariant?,
            protected_skeleton: protected_skeleton?,
            erased_structure: erased_structure?,
            non_claims: non_claims?,
            extra: extra_of(
                d,
                &["excludes_anomaly", "preserves_invariant", "protected_skeleton", "erased_structure", "non_claims"],
            ),
        })
    }
}

/// `ObstructionSubstrate`.
#[derive(Clone, Debug, PartialEq)]
pub struct ObstructionSubstrate {
    pub policy_ref: Option<String>,
    pub finite_carrier: Option<PyDict>,
    pub cochain_complex: Option<PyDict>,
    pub obstruction_class: Option<PyDict>,
    pub carrier_realization: Option<PyDict>,
    pub geometry_module: Option<String>,
    pub gauge_metric_selector: Option<String>,
    pub extra: PyDict,
}

impl ObstructionSubstrate {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let policy_ref = optional(d, "policy_ref", loc, is, read_str);
        let finite_carrier = optional(d, "finite_carrier", loc, is, read_any_dict);
        let cochain_complex = optional(d, "cochain_complex", loc, is, read_any_dict);
        let obstruction_class = optional(d, "obstruction_class", loc, is, read_any_dict);
        let carrier_realization = optional(d, "carrier_realization", loc, is, read_any_dict);
        let geometry_module = optional(d, "geometry_module", loc, is, read_str);
        let gauge_metric_selector = optional(d, "gauge_metric_selector", loc, is, read_str);
        Some(ObstructionSubstrate {
            policy_ref: policy_ref?,
            finite_carrier: finite_carrier?,
            cochain_complex: cochain_complex?,
            obstruction_class: obstruction_class?,
            carrier_realization: carrier_realization?,
            geometry_module: geometry_module?,
            gauge_metric_selector: gauge_metric_selector?,
            extra: extra_of(
                d,
                &[
                    "policy_ref",
                    "finite_carrier",
                    "cochain_complex",
                    "obstruction_class",
                    "carrier_realization",
                    "geometry_module",
                    "gauge_metric_selector",
                ],
            ),
        })
    }
}

/// `Literal["true", "false", "conditional"] | bool`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LossLedgerRequired {
    /// One of the three literal strings.
    Literal(String),
    /// A boolean (lax-coerced).
    Bool(bool),
}

/// `CertificationSection`.
#[derive(Clone, Debug, PartialEq)]
pub struct CertificationSection {
    pub certificate_required: bool,
    pub certificate_kind: Option<String>,
    pub obstruction_class_required: bool,
    pub loss_ledger_required: LossLedgerRequired,
    pub loss_ledger_trigger_id: Option<String>,
    pub verifier_required: bool,
    pub extra: PyDict,
}

impl Default for CertificationSection {
    fn default() -> Self {
        CertificationSection {
            certificate_required: false,
            certificate_kind: None,
            obstruction_class_required: false,
            loss_ledger_required: LossLedgerRequired::Bool(false),
            loss_ledger_trigger_id: None,
            verifier_required: false,
            extra: PyDict::new(),
        }
    }
}

fn read_loss_ledger(v: &PyValue, loc: &str, is: &mut Issues) -> Option<LossLedgerRequired> {
    const LITS: [&str; 3] = ["true", "false", "conditional"];
    if let PyValue::Str(s) = v {
        if LITS.contains(&s.as_str()) {
            return Some(LossLedgerRequired::Literal(s.clone()));
        }
    }
    if let Some(b) = lax_bool(v) {
        return Some(LossLedgerRequired::Bool(b));
    }
    let mut scratch = Issues::default();
    read_literal(v, &LITS, &join(loc, "literal['true','false','conditional']"), &mut scratch);
    read_bool(v, &join(loc, "bool"), &mut scratch);
    is.0.extend(scratch.0);
    None
}

impl CertificationSection {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let certificate_required = with_default(d, "certificate_required", loc, is, || false, read_bool);
        let certificate_kind = optional(d, "certificate_kind", loc, is, read_str);
        let obstruction_class_required =
            with_default(d, "obstruction_class_required", loc, is, || false, read_bool);
        let loss_ledger_required = with_default(
            d,
            "loss_ledger_required",
            loc,
            is,
            || LossLedgerRequired::Bool(false),
            read_loss_ledger,
        );
        let loss_ledger_trigger_id = optional(d, "loss_ledger_trigger_id", loc, is, read_str);
        let verifier_required = with_default(d, "verifier_required", loc, is, || false, read_bool);
        Some(CertificationSection {
            certificate_required: certificate_required?,
            certificate_kind: certificate_kind?,
            obstruction_class_required: obstruction_class_required?,
            loss_ledger_required: loss_ledger_required?,
            loss_ledger_trigger_id: loss_ledger_trigger_id?,
            verifier_required: verifier_required?,
            extra: extra_of(
                d,
                &[
                    "certificate_required",
                    "certificate_kind",
                    "obstruction_class_required",
                    "loss_ledger_required",
                    "loss_ledger_trigger_id",
                    "verifier_required",
                ],
            ),
        })
    }
}

/// `AuthorizationSection`; `certified_implies_authorized` must be false.
#[derive(Clone, Debug, PartialEq)]
pub struct AuthorizationSection {
    pub authorized_by: Option<String>,
    pub certified_implies_authorized: bool,
    pub extra: PyDict,
}

impl Default for AuthorizationSection {
    fn default() -> Self {
        AuthorizationSection { authorized_by: None, certified_implies_authorized: false, extra: PyDict::new() }
    }
}

/// The shared `must_be_false` field validator.
pub(crate) fn must_be_false(v: &PyValue, loc: &str, is: &mut Issues) -> Option<bool> {
    let b = read_bool(v, loc, is)?;
    if b {
        is.push(loc, "value_error", "Value error, certified_implies_authorized must strictly be False");
        return None;
    }
    Some(b)
}

impl AuthorizationSection {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let authorized_by = optional(d, "authorized_by", loc, is, read_str);
        let cia = with_default(d, "certified_implies_authorized", loc, is, || false, must_be_false);
        Some(AuthorizationSection {
            authorized_by: authorized_by?,
            certified_implies_authorized: cia?,
            extra: extra_of(d, &["authorized_by", "certified_implies_authorized"]),
        })
    }
}

/// `NormalFormContract`: one contract document.
#[derive(Clone, Debug, PartialEq)]
pub struct NormalFormContract {
    pub schema_version: String,
    pub schema_ref: Option<String>,
    pub contract_kind: String,
    pub identity: ContractIdentity,
    pub classification: ContractClassification,
    pub purpose: ContractPurpose,
    pub obstruction_substrate: Option<ObstructionSubstrate>,
    pub declarations_required: Vec<PyValue>,
    pub evidence_required: Vec<PyValue>,
    pub validation_criteria: Vec<PyValue>,
    pub proof_obligations: Vec<PyValue>,
    pub terminal_routes: Vec<String>,
    /// Local route to canonical terminal, in document order.
    pub terminal_route_map: Vec<(String, String)>,
    pub certification: CertificationSection,
    pub authorization: AuthorizationSection,
    pub failure_modes: Vec<PyValue>,
    pub examples: Vec<PyValue>,
    pub references: Vec<PyValue>,
    pub definition: Option<PyDict>,
    pub extra: PyDict,
}

const CONTRACT_FIELDS: [&str; 19] = [
    "schema_version",
    "schema_ref",
    "contract_kind",
    "identity",
    "classification",
    "purpose",
    "obstruction_substrate",
    "declarations_required",
    "evidence_required",
    "validation_criteria",
    "proof_obligations",
    "terminal_routes",
    "terminal_route_map",
    "certification",
    "authorization",
    "failure_modes",
    "examples",
    "references",
    "definition",
];

fn read_route_map(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Vec<(String, String)>> {
    let map = read_dict(v, loc, is, read_str)?;
    for (local, target) in &map {
        if !CANONICAL_TERMINALS.contains(&target.as_str()) {
            let mut sorted: Vec<&str> = CANONICAL_TERMINALS.to_vec();
            sorted.sort();
            let listing: Vec<String> = sorted.iter().map(|s| format!("'{s}'")).collect();
            is.push(
                loc,
                "value_error",
                format!(
                    "Value error, Terminal route '{local}' maps to '{target}', which is not a canonical terminal in [{}]",
                    listing.join(", ")
                ),
            );
            return None;
        }
    }
    Some(map)
}

impl NormalFormContract {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let schema_version =
            with_default(d, "schema_version", loc, is, || "smplx.nf.contract.v0".to_string(), read_str);
        let schema_ref = optional(d, "schema_ref", loc, is, read_str);
        let contract_kind = with_default(d, "contract_kind", loc, is, || "normal_form_contract".to_string(), |v, l, i| {
            read_literal(v, &CONTRACT_KINDS, l, i)
        });
        let identity = required(d, "identity", loc, is, ContractIdentity::read);
        let classification = required(d, "classification", loc, is, ContractClassification::read);
        let purpose = required(d, "purpose", loc, is, ContractPurpose::read);
        let obstruction_substrate = optional(d, "obstruction_substrate", loc, is, ObstructionSubstrate::read);
        let list = |key: &str, is: &mut Issues| with_default(d, key, loc, is, Vec::new, read_any_list);
        let declarations_required = list("declarations_required", is);
        let evidence_required = list("evidence_required", is);
        let validation_criteria = list("validation_criteria", is);
        let proof_obligations = list("proof_obligations", is);
        let terminal_routes = with_default(d, "terminal_routes", loc, is, Vec::new, read_str_list);
        let terminal_route_map = with_default(d, "terminal_route_map", loc, is, Vec::new, read_route_map);
        let certification =
            with_default(d, "certification", loc, is, CertificationSection::default, CertificationSection::read);
        let authorization =
            with_default(d, "authorization", loc, is, AuthorizationSection::default, AuthorizationSection::read);
        let failure_modes = list("failure_modes", is);
        let examples = list("examples", is);
        let references = list("references", is);
        let definition = optional(d, "definition", loc, is, read_any_dict);
        let model = NormalFormContract {
            schema_version: schema_version?,
            schema_ref: schema_ref?,
            contract_kind: contract_kind?,
            identity: identity?,
            classification: classification?,
            purpose: purpose?,
            obstruction_substrate: obstruction_substrate?,
            declarations_required: declarations_required?,
            evidence_required: evidence_required?,
            validation_criteria: validation_criteria?,
            proof_obligations: proof_obligations?,
            terminal_routes: terminal_routes?,
            terminal_route_map: terminal_route_map?,
            certification: certification?,
            authorization: authorization?,
            failure_modes: failure_modes?,
            examples: examples?,
            references: references?,
            definition: definition?,
            extra: extra_of(d, &CONTRACT_FIELDS),
        };
        model.protected_nf_checklist(loc, is)?;
        Some(model)
    }

    /// `validate_protected_nf_checklist`: the anti-slop rule for normal forms.
    fn protected_nf_checklist(&self, loc: &str, is: &mut Issues) -> Option<()> {
        let is_nf = ["normal_form", "certified_normal_form", "authorized_normal_form"]
            .contains(&self.classification.hierarchy_level.as_str());
        if !is_nf {
            return Some(());
        }
        let id = &self.identity.id;
        let anomaly = py_strip(&self.purpose.excludes_anomaly);
        let message = if anomaly.is_empty() || ["none", "n/a", "not applicable"].contains(&anomaly.to_lowercase().as_str()) {
            Some(format!(
                "Value error, Contract '{id}' has hierarchy_level '{}' but excludes no non-trivial anomaly. Non-reducing carriers must use form or genesis_form.",
                self.classification.hierarchy_level
            ))
        } else if self.purpose.non_claims.is_empty() {
            Some(format!("Value error, Contract '{id}' must declare non-empty purpose.non_claims."))
        } else if self.terminal_routes.is_empty() || self.terminal_route_map.is_empty() {
            Some(format!("Value error, Contract '{id}' must declare terminal_routes and a terminal_route_map."))
        } else {
            None
        };
        match message {
            Some(m) => {
                is.push(loc, "value_error", m);
                None
            }
            None => Some(()),
        }
    }

    /// `NormalFormContract.model_validate(data)`.
    pub fn model_validate(data: &PyValue) -> Result<Self, super::SchemaIssues> {
        let mut is = Issues::default();
        let got = Self::read(data, "", &mut is);
        finish(got, is)
    }

    /// `NormalFormContract.from_yaml_file(path)`, reading the JSON copy.
    pub fn from_json_file(path: &Path) -> Result<Self, GoldenError> {
        let data = load_file(path)?;
        Self::model_validate(&data).map_err(GoldenError::Invalid)
    }
}

/// `TriggerDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TriggerDefinition {
    pub description: String,
}

/// `EnumFieldSpec` (extra keys allowed).
#[derive(Clone, Debug, PartialEq)]
pub struct EnumFieldSpec {
    pub values: Vec<String>,
    pub extra: PyDict,
}

fn read_enum_spec(v: &PyValue, loc: &str, is: &mut Issues) -> Option<EnumFieldSpec> {
    let d = as_model(v, loc, is)?;
    let values = required(d, "enum", loc, is, read_str_list)?;
    Some(EnumFieldSpec { values, extra: extra_of(d, &["enum"]) })
}

/// `NormalFormContractMetaSchema`: `normal_form_contract_schema` itself.
#[derive(Clone, Debug, PartialEq)]
pub struct NormalFormContractMetaSchema {
    pub schema_version: String,
    pub description: String,
    pub required_top_level_sections: Vec<String>,
    pub contract_kinds: EnumFieldSpec,
    pub section_definitions: PyDict,
    pub canonical_terminals: EnumFieldSpec,
    pub loss_ledger_trigger_registry: Vec<(String, TriggerDefinition)>,
    /// `protected_nf_checklist.rule`.
    pub protected_nf_checklist_rule: String,
    pub extra: PyDict,
}

impl NormalFormContractMetaSchema {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        let schema_version = required(d, "schema_version", loc, is, |v, l, i| {
            read_literal(v, &["smplx.nf.contract_schema.v1"], l, i)
        });
        let description = required(d, "description", loc, is, read_str);
        let sections = required(d, "required_top_level_sections", loc, is, read_str_list);
        let contract_kinds = required(d, "contract_kinds", loc, is, read_enum_spec);
        let section_definitions = required(d, "section_definitions", loc, is, read_any_dict);
        let canonical_terminals = required(d, "canonical_terminals", loc, is, |v, l, i| {
            let spec = read_enum_spec(v, l, i)?;
            let mut unknown: Vec<&String> =
                spec.values.iter().filter(|t| !CANONICAL_TERMINALS.contains(&t.as_str())).collect();
            if !unknown.is_empty() {
                unknown.sort();
                unknown.dedup();
                let names: Vec<String> = unknown.iter().map(|s| format!("'{s}'")).collect();
                i.push(l, "value_error", format!("Value error, Meta-schema has unknown canonical terminals: {{{}}}", names.join(", ")));
                return None;
            }
            Some(spec)
        });
        let registry = required(d, "loss_ledger_trigger_registry", loc, is, |v, l, i| {
            read_dict(v, l, i, |x, xl, xi| {
                let m = as_model(x, xl, xi)?;
                forbid_extra(m, &["description"], xl, xi);
                let description = required(m, "description", xl, xi, read_str)?;
                Some(TriggerDefinition { description })
            })
        });
        let checklist = required(d, "protected_nf_checklist", loc, is, |v, l, i| {
            let m = as_model(v, l, i)?;
            forbid_extra(m, &["rule"], l, i);
            required(m, "rule", l, i, read_str)
        });
        Some(NormalFormContractMetaSchema {
            schema_version: schema_version?,
            description: description?,
            required_top_level_sections: sections?,
            contract_kinds: contract_kinds?,
            section_definitions: section_definitions?,
            canonical_terminals: canonical_terminals?,
            loss_ledger_trigger_registry: registry?,
            protected_nf_checklist_rule: checklist?,
            extra: extra_of(
                d,
                &[
                    "schema_version",
                    "description",
                    "required_top_level_sections",
                    "contract_kinds",
                    "section_definitions",
                    "canonical_terminals",
                    "loss_ledger_trigger_registry",
                    "protected_nf_checklist",
                ],
            ),
        })
    }

    /// `NormalFormContractMetaSchema.model_validate(data)`.
    pub fn model_validate(data: &PyValue) -> Result<Self, super::SchemaIssues> {
        let mut is = Issues::default();
        let got = Self::read(data, "", &mut is);
        finish(got, is)
    }

    /// `NormalFormContractMetaSchema.from_yaml_file(path)`, reading the JSON copy.
    pub fn from_json_file(path: &Path) -> Result<Self, GoldenError> {
        let data = load_file(path)?;
        Self::model_validate(&data).map_err(GoldenError::Invalid)
    }
}
