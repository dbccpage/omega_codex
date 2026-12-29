//! Models for the normal-form definitions document.
//!
//! Ports `normal_forms/_golden_nfs/normal_form_definitions.py`: the
//! Quadrilateral Criterion of true normal forms, the classical relational
//! dependency algebra, MSS-N levels, Fermion Sign Problem forms and the
//! Discrete Deformation Calculus operational laws. Every model forbids extra keys.
//!
//! AuthorityEffect: None.

use std::path::Path;

use super::lax::*;
use super::{finish, load_file, GoldenError, SchemaIssues};
use crate::contracts::pyvalue::{PyDict, PyValue};

/// Reads required string fields, in order; `None` when any failed.
fn strs(d: &PyDict, keys: &[&str], loc: &str, is: &mut Issues) -> Option<Vec<String>> {
    let got: Vec<Option<String>> = keys.iter().map(|k| required(d, k, loc, is, read_str)).collect();
    got.into_iter().collect()
}

fn opt_str(d: &PyDict, key: &str, loc: &str, is: &mut Issues) -> Option<Option<String>> {
    optional(d, key, loc, is, read_str)
}

/// `PillarDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PillarDefinition {
    pub pillar_index: String,
    pub id: String,
    pub name: String,
    pub requirement: String,
    pub formal_condition: String,
}

fn read_pillar(v: &PyValue, loc: &str, is: &mut Issues) -> Option<PillarDefinition> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["pillar_index", "id", "name", "requirement", "formal_condition"], loc, is);
    let index = required(d, "pillar_index", loc, is, |v, l, i| read_literal(v, &["I", "II", "III", "IV"], l, i));
    let s = strs(d, &["id", "name", "requirement", "formal_condition"], loc, is);
    let [id, name, requirement, formal_condition]: [String; 4] = s?.try_into().ok()?;
    Some(PillarDefinition { pillar_index: index?, id, name, requirement, formal_condition })
}

/// `QuadrilateralCriterion`: the pillars must be exactly I, II, III, IV in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadrilateralCriterion {
    pub summary: String,
    pub pillars: Vec<PillarDefinition>,
}

impl QuadrilateralCriterion {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        forbid_extra(d, &["summary", "pillars"], loc, is);
        let summary = required(d, "summary", loc, is, read_str);
        let pillars = required(d, "pillars", loc, is, |v, l, i| {
            let ps = read_list(v, l, i, read_pillar)?;
            let indices: Vec<&str> = ps.iter().map(|p| p.pillar_index.as_str()).collect();
            if indices != ["I", "II", "III", "IV"] {
                let shown: Vec<String> = indices.iter().map(|s| format!("'{s}'")).collect();
                i.push(l, "value_error", format!("Value error, Pillars must be exactly [I, II, III, IV], got [{}]", shown.join(", ")));
                return None;
            }
            Some(ps)
        });
        Some(QuadrilateralCriterion { summary: summary?, pillars: pillars? })
    }

    /// `QuadrilateralCriterion.model_validate(data)`.
    pub fn model_validate(data: &PyValue) -> Result<Self, SchemaIssues> {
        let mut is = Issues::default();
        let got = Self::read(data, "", &mut is);
        finish(got, is)
    }
}

/// `RelationalConcept`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationalConcept {
    pub name: String,
    pub formal_definition: String,
    pub description: String,
}

fn read_concept(v: &PyValue, loc: &str, is: &mut Issues) -> Option<RelationalConcept> {
    let d = as_model(v, loc, is)?;
    let keys = ["name", "formal_definition", "description"];
    forbid_extra(d, &keys, loc, is);
    let [name, formal_definition, description]: [String; 3] = strs(d, &keys, loc, is)?.try_into().ok()?;
    Some(RelationalConcept { name, formal_definition, description })
}

/// `DependencyAlgebraSection`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependencyAlgebraSection {
    pub functional_dependency: RelationalConcept,
    pub armstrongs_axioms: Vec<String>,
    pub superkeys_and_candidate_keys: RelationalConcept,
    pub prime_and_non_prime_attributes: RelationalConcept,
    pub multivalued_dependency: RelationalConcept,
    pub join_dependency: RelationalConcept,
    pub reconstruction_theorems: Vec<(String, String)>,
}

fn read_algebra(v: &PyValue, loc: &str, is: &mut Issues) -> Option<DependencyAlgebraSection> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "functional_dependency",
            "armstrongs_axioms",
            "superkeys_and_candidate_keys",
            "prime_and_non_prime_attributes",
            "multivalued_dependency",
            "join_dependency",
            "reconstruction_theorems",
        ],
        loc,
        is,
    );
    let fd = required(d, "functional_dependency", loc, is, read_concept);
    let axioms = required(d, "armstrongs_axioms", loc, is, read_str_list);
    let keys = required(d, "superkeys_and_candidate_keys", loc, is, read_concept);
    let prime = required(d, "prime_and_non_prime_attributes", loc, is, read_concept);
    let mvd = required(d, "multivalued_dependency", loc, is, read_concept);
    let jd = required(d, "join_dependency", loc, is, read_concept);
    let theorems = required(d, "reconstruction_theorems", loc, is, |v, l, i| read_dict(v, l, i, read_str));
    Some(DependencyAlgebraSection {
        functional_dependency: fd?,
        armstrongs_axioms: axioms?,
        superkeys_and_candidate_keys: keys?,
        prime_and_non_prime_attributes: prime?,
        multivalued_dependency: mvd?,
        join_dependency: jd?,
        reconstruction_theorems: theorems?,
    })
}

/// `ClassicalSpectrumDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalSpectrumDefinition {
    pub id: String,
    pub short_name: String,
    pub author: String,
    pub year: Option<i128>,
    pub structural_invariant: String,
    pub anomaly_excluded: String,
    pub lossless_join_property: String,
    pub dependency_preservation: Option<String>,
    pub qualifies_as_true_normal_form: bool,
    pub qualification_gap: Option<String>,
    pub key_component_screen: Option<String>,
}

fn read_classical(v: &PyValue, loc: &str, is: &mut Issues) -> Option<ClassicalSpectrumDefinition> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "id",
            "short_name",
            "author",
            "year",
            "structural_invariant",
            "anomaly_excluded",
            "lossless_join_property",
            "dependency_preservation",
            "qualifies_as_true_normal_form",
            "qualification_gap",
            "key_component_screen",
        ],
        loc,
        is,
    );
    let head = strs(d, &["id", "short_name", "author"], loc, is);
    let year = optional(d, "year", loc, is, read_int);
    let body = strs(d, &["structural_invariant", "anomaly_excluded", "lossless_join_property"], loc, is);
    let dp = opt_str(d, "dependency_preservation", loc, is);
    let q = required(d, "qualifies_as_true_normal_form", loc, is, read_bool);
    let gap = opt_str(d, "qualification_gap", loc, is);
    let kcs = opt_str(d, "key_component_screen", loc, is);
    let [id, short_name, author]: [String; 3] = head?.try_into().ok()?;
    let [structural_invariant, anomaly_excluded, lossless_join_property]: [String; 3] = body?.try_into().ok()?;
    Some(ClassicalSpectrumDefinition {
        id,
        short_name,
        author,
        year: year?,
        structural_invariant,
        anomaly_excluded,
        lossless_join_property,
        dependency_preservation: dp?,
        qualifies_as_true_normal_form: q?,
        qualification_gap: gap?,
        key_component_screen: kcs?,
    })
}

/// `MssnLevelDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MssnLevelDefinition {
    pub id: String,
    pub short_name: String,
    pub levels: String,
    pub spec_files: Vec<String>,
    pub anomaly_excluded: String,
    pub preserved_invariant: String,
    pub lossless_reconstruction: String,
    pub claim_hygiene_note: Option<String>,
    pub nomenclature_note: Option<String>,
}

fn read_mssn(v: &PyValue, loc: &str, is: &mut Issues) -> Option<MssnLevelDefinition> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "id",
            "short_name",
            "levels",
            "spec_files",
            "anomaly_excluded",
            "preserved_invariant",
            "lossless_reconstruction",
            "claim_hygiene_note",
            "nomenclature_note",
        ],
        loc,
        is,
    );
    let head = strs(d, &["id", "short_name", "levels"], loc, is);
    let files = required(d, "spec_files", loc, is, read_str_list);
    let body = strs(d, &["anomaly_excluded", "preserved_invariant", "lossless_reconstruction"], loc, is);
    let hygiene = opt_str(d, "claim_hygiene_note", loc, is);
    let naming = opt_str(d, "nomenclature_note", loc, is);
    let [id, short_name, levels]: [String; 3] = head?.try_into().ok()?;
    let [anomaly_excluded, preserved_invariant, lossless_reconstruction]: [String; 3] = body?.try_into().ok()?;
    Some(MssnLevelDefinition {
        id,
        short_name,
        levels,
        spec_files: files?,
        anomaly_excluded,
        preserved_invariant,
        lossless_reconstruction,
        claim_hygiene_note: hygiene?,
        nomenclature_note: naming?,
    })
}

/// `FspNormalFormDefinition` (all ten fields are strings, kept in declared order).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FspNormalFormDefinition {
    pub id: String,
    pub short_name: String,
    pub domain: String,
    pub transformation_group: String,
    pub target_property: String,
    pub anomaly_excluded: String,
    pub necessary_and_sufficient_criterion: String,
    pub reconstruction_theorem: String,
    pub positive_witness: String,
    pub negative_witness_obstruction: String,
}

fn read_fsp(v: &PyValue, loc: &str, is: &mut Issues) -> Option<FspNormalFormDefinition> {
    let d = as_model(v, loc, is)?;
    let keys = [
        "id",
        "short_name",
        "domain",
        "transformation_group",
        "target_property",
        "anomaly_excluded",
        "necessary_and_sufficient_criterion",
        "reconstruction_theorem",
        "positive_witness",
        "negative_witness_obstruction",
    ];
    forbid_extra(d, &keys, loc, is);
    let [id, short_name, domain, transformation_group, target_property, anomaly_excluded, necessary_and_sufficient_criterion, reconstruction_theorem, positive_witness, negative_witness_obstruction]: [String; 10] =
        strs(d, &keys, loc, is)?.try_into().ok()?;
    Some(FspNormalFormDefinition {
        id,
        short_name,
        domain,
        transformation_group,
        target_property,
        anomaly_excluded,
        necessary_and_sufficient_criterion,
        reconstruction_theorem,
        positive_witness,
        negative_witness_obstruction,
    })
}

/// `DdcRuneDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DdcRuneDefinition {
    pub letter: String,
    pub name: String,
    pub description: String,
}

fn read_rune(v: &PyValue, loc: &str, is: &mut Issues) -> Option<DdcRuneDefinition> {
    let d = as_model(v, loc, is)?;
    let keys = ["letter", "name", "description"];
    forbid_extra(d, &keys, loc, is);
    let [letter, name, description]: [String; 3] = strs(d, &keys, loc, is)?.try_into().ok()?;
    Some(DdcRuneDefinition { letter, name, description })
}

/// `DdcOperationalNormalFormDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DdcOperationalNormalFormDefinition {
    pub contract_id: String,
    pub short_name: String,
    pub name: String,
    pub family: String,
    pub runes: Vec<String>,
    pub target_runtime_law: String,
    pub domain: String,
    pub anomaly_excluded: String,
    pub preserved_invariant: String,
    pub reconstruction_theorem: String,
}

fn read_ddc_form(v: &PyValue, loc: &str, is: &mut Issues) -> Option<DdcOperationalNormalFormDefinition> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "contract_id",
            "short_name",
            "name",
            "family",
            "runes",
            "target_runtime_law",
            "domain",
            "anomaly_excluded",
            "preserved_invariant",
            "reconstruction_theorem",
        ],
        loc,
        is,
    );
    let head = strs(d, &["contract_id", "short_name", "name", "family"], loc, is);
    let runes = required(d, "runes", loc, is, read_str_list);
    let body = strs(
        d,
        &["target_runtime_law", "domain", "anomaly_excluded", "preserved_invariant", "reconstruction_theorem"],
        loc,
        is,
    );
    let [contract_id, short_name, name, family]: [String; 4] = head?.try_into().ok()?;
    let [target_runtime_law, domain, anomaly_excluded, preserved_invariant, reconstruction_theorem]: [String; 5] =
        body?.try_into().ok()?;
    Some(DdcOperationalNormalFormDefinition {
        contract_id,
        short_name,
        name,
        family,
        runes: runes?,
        target_runtime_law,
        domain,
        anomaly_excluded,
        preserved_invariant,
        reconstruction_theorem,
    })
}

/// The root of the definitions document. The Python class name carries a
/// word this codebase does not use in identifiers, so it is shortened here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalFormDefinitions {
    pub definitions_id: String,
    pub status: String,
    pub authority_effect: String,
    pub treatise_title: String,
    pub abstract_text: String,
    pub governing_councils: Vec<String>,
    pub quadrilateral_criterion: QuadrilateralCriterion,
    pub relational_substrate: Vec<(String, RelationalConcept)>,
    pub dependency_algebra: DependencyAlgebraSection,
    pub classical_spectrum: Vec<ClassicalSpectrumDefinition>,
    pub mssn_levels_spectrum: Vec<MssnLevelDefinition>,
    pub fsp_normal_forms: Vec<FspNormalFormDefinition>,
    pub ddc_alphabet: Vec<DdcRuneDefinition>,
    pub ddc_operational_normal_forms: Vec<DdcOperationalNormalFormDefinition>,
    pub references: Vec<String>,
}

impl NormalFormDefinitions {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        forbid_extra(
            d,
            &[
                "definitions_id",
                "status",
                "authority_effect",
                "treatise_title",
                "abstract",
                "governing_councils",
                "quadrilateral_criterion",
                "relational_substrate",
                "dependency_algebra",
                "classical_spectrum",
                "mssn_levels_spectrum",
                "fsp_normal_forms",
                "ddc_alphabet",
                "ddc_operational_normal_forms",
                "references",
            ],
            loc,
            is,
        );
        let definitions_id = required(d, "definitions_id", loc, is, |v, l, i| {
            read_literal(v, &["coda.normal_form_foundational_definitions.v1"], l, i)
        });
        let status = required(d, "status", loc, is, |v, l, i| read_literal(v, &["CANONICAL_SPECIFICATION"], l, i));
        let authority_effect = required(d, "authority_effect", loc, is, |v, l, i| read_literal(v, &["None"], l, i));
        let treatise_title = required(d, "treatise_title", loc, is, read_str);
        let abstract_text = required(d, "abstract", loc, is, read_str);
        let councils = required(d, "governing_councils", loc, is, read_str_list);
        let quad = required(d, "quadrilateral_criterion", loc, is, QuadrilateralCriterion::read);
        let substrate = required(d, "relational_substrate", loc, is, |v, l, i| read_dict(v, l, i, read_concept));
        let algebra = required(d, "dependency_algebra", loc, is, read_algebra);
        let classical = required(d, "classical_spectrum", loc, is, |v, l, i| read_list(v, l, i, read_classical));
        let mssn = required(d, "mssn_levels_spectrum", loc, is, |v, l, i| read_list(v, l, i, read_mssn));
        let fsp = required(d, "fsp_normal_forms", loc, is, |v, l, i| read_list(v, l, i, read_fsp));
        let alphabet = required(d, "ddc_alphabet", loc, is, |v, l, i| read_list(v, l, i, read_rune));
        let ddc = required(d, "ddc_operational_normal_forms", loc, is, |v, l, i| read_list(v, l, i, read_ddc_form));
        let references = required(d, "references", loc, is, read_str_list);
        Some(NormalFormDefinitions {
            definitions_id: definitions_id?,
            status: status?,
            authority_effect: authority_effect?,
            treatise_title: treatise_title?,
            abstract_text: abstract_text?,
            governing_councils: councils?,
            quadrilateral_criterion: quad?,
            relational_substrate: substrate?,
            dependency_algebra: algebra?,
            classical_spectrum: classical?,
            mssn_levels_spectrum: mssn?,
            fsp_normal_forms: fsp?,
            ddc_alphabet: alphabet?,
            ddc_operational_normal_forms: ddc?,
            references: references?,
        })
    }

    /// `model_validate(data)` on the definitions model.
    pub fn model_validate(data: &PyValue) -> Result<Self, SchemaIssues> {
        let mut is = Issues::default();
        let got = Self::read(data, "", &mut is);
        finish(got, is)
    }

    /// `from_yaml_file(path)` on the definitions model, reading the JSON copy.
    pub fn from_json_file(path: &Path) -> Result<Self, GoldenError> {
        let data = load_file(path)?;
        Self::model_validate(&data).map_err(GoldenError::Invalid)
    }
}
