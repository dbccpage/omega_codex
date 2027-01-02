//! Residual laws and the licensing boundary of the Woland residual algebra.
//!
//! AuthorityEffect: None. Ported from the Python
//! `omega_engine_woland.domain.residual_algebra` modules (`residual_sorts.py`,
//! `licensing_boundary.py`). Masses, risks and valuation components arrive as
//! exact text: a decimal or exponent literal (the Python `repr` of a float),
//! an integer, or `p/q`. They are compared as exact rationals; a non-finite or
//! malformed number is a typed refusal. The proposed token is a proposal
//! string only; nothing here admits, promotes or authorizes a transition.

use crate::stage::exact::rational;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

pub const R_EXACTNESS_WITNESS: &str = "exactness_witness_residual";
pub const PROPOSED_TOKEN: &str =
    "proposal:residual_admissible_transition_token:authority_effect_none";
pub const NUMBER_REFUSAL: &str = "WOLAND_DOMAIN_NUMBER_INVALID";

/// A typed refusal with a stable code.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomainRefusal {
    pub code: String,
    pub message: String,
}

impl DomainRefusal {
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            message: message.into(),
        }
    }
}

/// Parse one exact number from its wire text.
pub fn exact(field: &str, raw: &str) -> Result<BigRational, DomainRefusal> {
    rational(raw).ok_or_else(|| {
        DomainRefusal::new(
            NUMBER_REFUSAL,
            format!("{field} is not a finite exact number: {raw:?}"),
        )
    })
}

fn optional(field: &str, raw: &Option<String>) -> Result<Option<BigRational>, DomainRefusal> {
    raw.as_deref().map(|text| exact(field, text)).transpose()
}

/// `Residual1Cochain.is_exact`: zero mass and no defect markers.
pub fn cochain_is_exact(mass: &BigRational, defect_count: usize) -> bool {
    mass.is_zero() && defect_count == 0
}

/// The four valuation components; `None` means not measured.
#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValuationWire {
    pub phi_1: Option<String>,
    pub gamma_2: Option<String>,
    pub phi_ret: Option<String>,
    pub phi_claim: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ValuationClass {
    pub is_measured: bool,
    pub is_exact_coboundary: bool,
    pub has_defects: bool,
}

struct Valuation {
    phi_1: Option<BigRational>,
    gamma_2: Option<BigRational>,
    phi_ret: Option<BigRational>,
    phi_claim: Option<BigRational>,
}

fn valuation(wire: &ValuationWire) -> Result<Valuation, DomainRefusal> {
    Ok(Valuation {
        phi_1: optional("phi_1", &wire.phi_1)?,
        gamma_2: optional("gamma_2", &wire.gamma_2)?,
        phi_ret: optional("phi_ret", &wire.phi_ret)?,
        phi_claim: optional("phi_claim", &wire.phi_claim)?,
    })
}

/// `ValuationReceipt.is_measured`, `is_exact_coboundary` and `has_defects`.
pub fn classify_valuation(wire: &ValuationWire) -> Result<ValuationClass, DomainRefusal> {
    let v = valuation(wire)?;
    let measured =
        v.phi_1.is_some() && v.gamma_2.is_some() && v.phi_ret.is_some() && v.phi_claim.is_some();
    let zero = |q: &Option<BigRational>| q.as_ref().is_some_and(Zero::is_zero);
    let exact = measured && zero(&v.phi_1) && zero(&v.gamma_2) && zero(&v.phi_ret);
    Ok(ValuationClass {
        is_measured: measured,
        is_exact_coboundary: exact,
        has_defects: measured && !exact,
    })
}

/// One operand of `Residual.absorb`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResidualWire {
    pub obligation_count: usize,
    pub risk: String,
}

/// Which operand supplies each part of the absorbed residual.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Absorbed {
    /// The right operand is the unit; the result is the left operand.
    Left,
    /// The left operand is the unit; the result is the right operand.
    Right,
    /// Obligations concatenate; the risk is the maximum, ties to the left.
    Combine { risk_from: &'static str },
}

fn is_unit(residual: &ResidualWire, risk: &BigRational) -> bool {
    residual.obligation_count == 0 && risk.is_zero()
}

/// `Residual.absorb`: a monoid with the empty residual as unit and the
/// supremum of risk. Python's `max` keeps the first operand on ties.
pub fn absorb(left: &ResidualWire, right: &ResidualWire) -> Result<Absorbed, DomainRefusal> {
    let left_risk = exact("left.risk", &left.risk)?;
    let right_risk = exact("right.risk", &right.risk)?;
    if is_unit(right, &right_risk) {
        return Ok(Absorbed::Left);
    }
    if is_unit(left, &left_risk) {
        return Ok(Absorbed::Right);
    }
    let risk_from = if left_risk >= right_risk {
        "left"
    } else {
        "right"
    };
    Ok(Absorbed::Combine { risk_from })
}

/// The exactness witness cochain offered to the licensing boundary.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WitnessWire {
    pub residual_sort: String,
    pub mass: String,
    pub defect_count: usize,
    /// Witness data items in order; non-text items arrive as `null`.
    pub witness_text: Vec<Option<String>>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProposeInput {
    pub target: ValuationWire,
    pub witness: Option<WitnessWire>,
    pub expected_sha256: Option<String>,
    pub authority_effect_ceiling: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Proposal {
    pub admissible: bool,
    pub token: Option<&'static str>,
    pub reasons: Vec<&'static str>,
}

/// `LicensingBoundary.propose_token`, with its reasons in the Python order.
pub fn propose_token(input: &ProposeInput) -> Result<Proposal, DomainRefusal> {
    let mut reasons = Vec::new();
    if input.authority_effect_ceiling != "None" {
        reasons.push("authority_effect_ceiling_exceeded");
    }
    let target = valuation(&input.target)?;
    let measured = classify_valuation(&input.target)?.is_measured;
    if !measured {
        reasons.push("target_valuation_not_measured");
    } else if target.phi_1.as_ref().is_some_and(Signed::is_positive) {
        reasons.push("target_residual_mass_nonzero");
    }
    match &input.witness {
        None => reasons.push("missing_exactness_witness_package"),
        Some(witness) => {
            let mass = exact("witness.mass", &witness.mass)?;
            if witness.residual_sort != R_EXACTNESS_WITNESS {
                reasons.push("witness_cochain_sort_mismatch");
            }
            if !cochain_is_exact(&mass, witness.defect_count) {
                reasons.push("exactness_witness_rejected");
            }
            if let Some(expected) = &input.expected_sha256 {
                let found = witness
                    .witness_text
                    .iter()
                    .flatten()
                    .find(|item| item.chars().count() == 64);
                if found != Some(expected) {
                    reasons.push("evidence_sha256_mismatch");
                }
            }
        }
    }
    let admissible = reasons.is_empty();
    Ok(Proposal {
        admissible,
        token: admissible.then_some(PROPOSED_TOKEN),
        reasons,
    })
}

fn decode<T: for<'de> Deserialize<'de>>(payload: &Value, key: &str) -> Result<T, DomainRefusal> {
    serde_json::from_value(payload.get(key).cloned().unwrap_or(Value::Null)).map_err(|error| {
        DomainRefusal::new("WOLAND_DOMAIN_INPUT_INVALID", format!("{key}: {error}"))
    })
}

/// Operations of this module, keyed by name; `None` for an unknown name.
pub fn dispatch(operation: &str, payload: &Value) -> Option<Result<Value, DomainRefusal>> {
    let answer = match operation {
        "cochain_is_exact" => (|| {
            let mass: String = decode(payload, "mass")?;
            let defects: usize = decode(payload, "defect_count")?;
            Ok(json!(cochain_is_exact(&exact("mass", &mass)?, defects)))
        })(),
        "valuation_classify" => decode::<ValuationWire>(payload, "valuation")
            .and_then(|wire| classify_valuation(&wire))
            .map(|class| json!(class)),
        "residual_absorb" => (|| {
            let left: ResidualWire = decode(payload, "left")?;
            let right: ResidualWire = decode(payload, "right")?;
            Ok(json!(absorb(&left, &right)?))
        })(),
        "licensing_propose" => decode::<ProposeInput>(payload, "input")
            .and_then(|input| propose_token(&input))
            .map(|proposal| json!(proposal)),
        _ => return None,
    };
    Some(answer)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(text: &str) -> BigRational {
        exact("x", text).unwrap()
    }

    fn measured(phi_1: &str) -> ValuationWire {
        ValuationWire {
            phi_1: Some(phi_1.into()),
            gamma_2: Some("0.0".into()),
            phi_ret: Some("0.0".into()),
            phi_claim: Some("0.0".into()),
        }
    }

    fn witness(sort: &str, mass: &str, defects: usize, text: &[&str]) -> WitnessWire {
        WitnessWire {
            residual_sort: sort.into(),
            mass: mass.into(),
            defect_count: defects,
            witness_text: text.iter().map(|t| Some((*t).to_owned())).collect(),
        }
    }

    #[test]
    fn python_float_reprs_parse_exactly() {
        assert!(q("0.0").is_zero() && q("-0.0").is_zero());
        assert_eq!(q("1e-05"), BigRational::new(1.into(), 100_000.into()));
        assert_eq!(
            q("2.5e+16"),
            BigRational::from_integer(25_000_000_000_000_000u64.into())
        );
        assert_eq!(exact("m", "nan").unwrap_err().code, NUMBER_REFUSAL);
        assert_eq!(exact("m", "inf").unwrap_err().code, NUMBER_REFUSAL);
    }

    #[test]
    fn exactness_needs_zero_mass_and_no_defects() {
        assert!(cochain_is_exact(&q("0"), 0));
        assert!(!cochain_is_exact(&q("1e-300"), 0));
        assert!(!cochain_is_exact(&q("0"), 1));
    }

    #[test]
    fn valuation_classes_follow_the_receipt_properties() {
        let exact_class = classify_valuation(&measured("0.0")).unwrap();
        assert!(exact_class.is_measured && exact_class.is_exact_coboundary);
        assert!(!exact_class.has_defects);
        let open = classify_valuation(&measured("0.5")).unwrap();
        assert!(open.has_defects && !open.is_exact_coboundary);
        let none = classify_valuation(&ValuationWire::default()).unwrap();
        assert_eq!(
            none,
            ValuationClass {
                is_measured: false,
                is_exact_coboundary: false,
                has_defects: false
            }
        );
    }

    #[test]
    fn absorb_is_a_monoid_with_ties_to_the_left() {
        let unit = ResidualWire {
            obligation_count: 0,
            risk: "0.0".into(),
        };
        let a = ResidualWire {
            obligation_count: 1,
            risk: "0.5".into(),
        };
        let b = ResidualWire {
            obligation_count: 1,
            risk: "0.5".into(),
        };
        let c = ResidualWire {
            obligation_count: 0,
            risk: "0.75".into(),
        };
        assert_eq!(absorb(&a, &unit).unwrap(), Absorbed::Left);
        assert_eq!(absorb(&unit, &a).unwrap(), Absorbed::Right);
        assert_eq!(
            absorb(&a, &b).unwrap(),
            Absorbed::Combine { risk_from: "left" }
        );
        assert_eq!(
            absorb(&a, &c).unwrap(),
            Absorbed::Combine { risk_from: "right" }
        );
    }

    #[test]
    fn licensing_lists_every_reason_in_order() {
        let input = ProposeInput {
            target: ValuationWire::default(),
            witness: Some(witness("other", "1.0", 1, &["short"])),
            expected_sha256: Some("a".repeat(64)),
            authority_effect_ceiling: "Root".into(),
        };
        assert_eq!(
            propose_token(&input).unwrap().reasons,
            vec![
                "authority_effect_ceiling_exceeded",
                "target_valuation_not_measured",
                "witness_cochain_sort_mismatch",
                "exactness_witness_rejected",
                "evidence_sha256_mismatch",
            ]
        );
    }

    #[test]
    fn licensing_proposes_only_for_an_exact_witnessed_target() {
        let sha = "b".repeat(64);
        let input = ProposeInput {
            target: measured("0.0"),
            witness: Some(witness(R_EXACTNESS_WITNESS, "0.0", 0, &["note", &sha])),
            expected_sha256: Some(sha.clone()),
            authority_effect_ceiling: "None".into(),
        };
        let proposal = propose_token(&input).unwrap();
        assert!(proposal.admissible && proposal.token == Some(PROPOSED_TOKEN));
        let missing = ProposeInput {
            witness: None,
            target: measured("0.25"),
            ..input
        };
        assert_eq!(
            propose_token(&missing).unwrap().reasons,
            vec![
                "target_residual_mass_nonzero",
                "missing_exactness_witness_package"
            ]
        );
    }

    #[test]
    fn a_negative_target_mass_is_not_a_nonzero_reason() {
        // Python compared `phi_1 > 0.0`; a negative valuation is not refused here.
        let input = ProposeInput {
            target: measured("-1.0"),
            witness: Some(witness(R_EXACTNESS_WITNESS, "0", 0, &[])),
            expected_sha256: None,
            authority_effect_ceiling: "None".into(),
        };
        assert!(propose_token(&input).unwrap().admissible);
    }
}
