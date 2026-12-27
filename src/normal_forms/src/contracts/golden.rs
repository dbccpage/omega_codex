//! Golden schema and definition tables (bounded finite slice) aligned with
//! `smplx.nf.contract.v0` / `v1` and the 113 live contract JSON documents.
//!
//! Sources: `python/normal_forms/_golden_nfs/{normal_form_contract_schema,
//! normal_form_definitions,normal_form_standard_schema}.py`.
//!
//! AuthorityEffect: None.

use crate::contracts::{CanonicalTerminal, ContractViolation};

/// Minimal required top-level fields shared by both wire `smplx.nf.contract.*`
/// documents and all 113 live corpus documents under
/// `dag/derivations/10_snf_retirement/contracts_json/`.
pub const REQUIRED_CONTRACT_FIELDS: [&str; 2] = ["schema_version", "identity"];

/// Field names admitted in the standard schema table.
pub const STANDARD_SCHEMA_FIELDS: [&str; 6] = [
    "contract_id",
    "family",
    "terminal_route",
    "evidence_boundary",
    "proof_obligations",
    "source_doc",
];

/// One golden definition row: identifier, short name, family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoldenDefinition {
    pub contract_id: &'static str,
    pub short_name: &'static str,
    pub family: &'static str,
    pub qualifies_as_true_normal_form: bool,
}

/// Golden definitions for the 11 classical true normal forms. These rows are
/// the demarcation anchor: no extended form may carry the true flag.
pub const CLASSICAL_DEFINITIONS: [GoldenDefinition; 11] = [
    GoldenDefinition {
        contract_id: "nf.classical.1nf",
        short_name: "1NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.2nf",
        short_name: "2NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.3nf",
        short_name: "3NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.eknf",
        short_name: "EKNF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.bcnf",
        short_name: "BCNF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.4nf",
        short_name: "4NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.etnf",
        short_name: "ETNF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.rfnf",
        short_name: "RFNF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.sknf",
        short_name: "SKNF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.5nf",
        short_name: "5NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
    GoldenDefinition {
        contract_id: "nf.classical.6nf",
        short_name: "6NF",
        family: "classical",
        qualifies_as_true_normal_form: true,
    },
];

/// Looks up a golden definition by contract identifier.
pub fn definition_for(contract_id: &str) -> Option<&'static GoldenDefinition> {
    CLASSICAL_DEFINITIONS
        .iter()
        .find(|d| d.contract_id == contract_id)
}

/// Checks a parsed JSON contract document against the live `smplx.nf.contract.*`
/// envelope requirements:
/// - `schema_version` and `identity` must be present.
/// - At least one terminal map (`terminal_route_map` or `canonical_terminal_map`
///   or `terminals`) must be present.
/// - An authority fence must be declared via top-level `authority_effect` /
///   `certified_implies_authorized` or the nested `authorization` block.
pub fn check_golden_fields(doc: &serde_json::Value) -> Vec<ContractViolation> {
    let mut out = Vec::new();
    let Some(obj) = doc.as_object() else {
        out.push(ContractViolation::ParseError {
            path: "<document>".to_string(),
            message: "contract document is not a JSON object".to_string(),
        });
        return out;
    };
    for field in REQUIRED_CONTRACT_FIELDS {
        if !obj.contains_key(field) {
            out.push(ContractViolation::EmptyIdentityField { field });
        }
    }
    let has_terminal_map = obj.contains_key("terminal_route_map")
        || obj.contains_key("canonical_terminal_map")
        || obj.contains_key("terminals");
    if !has_terminal_map {
        out.push(ContractViolation::EmptyIdentityField {
            field: "terminal_route_map",
        });
    }
    let has_authority_fence = obj.contains_key("authorization")
        || (obj.contains_key("authority_effect")
            && obj.contains_key("certified_implies_authorized"));
    if !has_authority_fence {
        out.push(ContractViolation::EmptyIdentityField {
            field: "authorization",
        });
    }
    out
}

/// Terminal route table check: every route token must name a member of the
/// closed 16-terminal vocabulary.
pub fn check_terminal_routes(routes: &[String]) -> Vec<ContractViolation> {
    let mut out = Vec::new();
    for route in routes {
        if CanonicalTerminal::parse(route).is_none() {
            out.push(ContractViolation::UnknownCanonicalTerminal {
                contract_id: String::new(),
                route: route.clone(),
                terminal: route.clone(),
            });
        }
    }
    out
}
