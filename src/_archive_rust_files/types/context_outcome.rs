//! One total outcome sum for computation-context operations (ticket BS-05).
//!
//! Every context operation ends in exactly one of four variants: `Resolved`
//! (a definite answer, including a proved negative), `Residual` (no definite
//! answer, with its cause), `Refused` (the request was not run) and `Stopped`
//! (a started run was stopped). Prices are exact text in a declared unit or
//! `"unknown"`; there is no float anywhere, and unknown is never zero.
//!
//! `OUTCOME_MAP` is the code copy of
//! `omega_engine_ppo/plans/germane_review_2026_11_10/outcome_map.md`; the test
//! `context_outcome` checks the two against each other row by row.
//!
//! The sum claims a total, exact wire vocabulary. It does not claim that any
//! outcome is correct; that is the operation's obligation.
//! AuthorityEffect: None.

use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Why no definite answer was reached (decision D3: three causes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ResidualCause {
    Compute,
    NoKnownAnswer,
    Time,
}

impl ResidualCause {
    pub const ALL: [ResidualCause; 3] = [Self::Compute, Self::NoKnownAnswer, Self::Time];

    /// The name used in `outcome_map.md` (`Residual{Compute}` and so on).
    pub fn map_name(self) -> &'static str {
        match self {
            Self::Compute => "Compute",
            Self::NoKnownAnswer => "NoKnownAnswer",
            Self::Time => "Time",
        }
    }
}

/// The unit of an exact price.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PriceUnit {
    /// Money, in integer micro-USD.
    Microusd,
    /// A declared count of work units (for example table rows).
    WorkUnits,
    /// The supplied price scale of an operation, as canonical `p` or `p/q`.
    InstrumentCost,
}

/// Why a price text was refused.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PriceError {
    #[error("price value must be canonical integer text for {0:?}")]
    NotCanonicalInteger(PriceUnit),
    #[error("price value must be canonical reduced nonnegative rational text")]
    NotCanonicalRational,
    #[error("price text is longer than {MAX_PRICE_TEXT} bytes")]
    TooLong,
    #[error("price must be the string \"unknown\" or an object with unit and value")]
    BadShape,
    /// Input text whose denominator lies outside its unit's declared
    /// admission domain (see [`Price::admit`]).
    #[error(transparent)]
    Domain(#[from] crate::exact_domain::DomainError),
}

/// Text cap checked before any parsing.
pub const MAX_PRICE_TEXT: usize = 4096;

/// An exact price in a declared unit, or `Unknown`.
///
/// Serialized as `"unknown"` or as `{"unit": ..., "value": "<text>"}`. A JSON
/// number, a decimal, an exponent, a sign, a leading zero or a non-reduced
/// fraction is refused.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Price {
    Exact { unit: PriceUnit, value: String },
    Unknown,
}

fn canonical_natural(text: &str) -> bool {
    text == "0"
        || (!text.is_empty() && !text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit()))
}

impl Price {
    /// Build an exact price, refusing any non-canonical text for the unit.
    pub fn exact(unit: PriceUnit, value: &str) -> Result<Self, PriceError> {
        if value.len() > MAX_PRICE_TEXT {
            return Err(PriceError::TooLong);
        }
        match unit {
            PriceUnit::Microusd | PriceUnit::WorkUnits => {
                if !canonical_natural(value) {
                    return Err(PriceError::NotCanonicalInteger(unit));
                }
            }
            PriceUnit::InstrumentCost => match value.split_once('/') {
                None if canonical_natural(value) => {}
                Some((n, d))
                    if canonical_natural(n)
                        && canonical_natural(d)
                        && d != "0"
                        && d != "1"
                        && n != "0"
                        && crate::exact_domain::canonical_parts(value).is_some() => {}
                _ => return Err(PriceError::NotCanonicalRational),
            },
        }
        Ok(Self::Exact {
            unit,
            value: value.to_string(),
        })
    }

    /// Admit a price supplied from outside: the canonical-text contract of
    /// [`Price::exact`], then the unit's declared admission domain. Use this
    /// at an input boundary only. An exact result is built with
    /// [`Price::exact`], because the admission domain is not closed under
    /// addition or scaling (`exact_domain`).
    pub fn admit(unit: PriceUnit, value: &str) -> Result<Self, PriceError> {
        let price = Self::exact(unit, value)?;
        let domain = match unit {
            PriceUnit::Microusd => crate::exact_domain::MICROUSD,
            PriceUnit::WorkUnits => crate::exact_domain::WORK_UNITS,
            PriceUnit::InstrumentCost => crate::exact_domain::INSTRUMENT_COST,
        };
        domain.check_text(value)?;
        Ok(price)
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExactWire {
    unit: PriceUnit,
    value: String,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum PriceWire {
    Text(String),
    Exact(ExactWire),
}

impl Serialize for Price {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Unknown => serializer.serialize_str("unknown"),
            Self::Exact { unit, value } => {
                // The public variant can be constructed without `exact()`.
                // Apply the same contract on output as on input.
                Self::exact(*unit, value).map_err(serde::ser::Error::custom)?;
                ExactWire {
                    unit: *unit,
                    value: value.clone(),
                }
                .serialize(serializer)
            }
        }
    }
}

impl<'de> Deserialize<'de> for Price {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        match PriceWire::deserialize(deserializer)
            .map_err(|_| D::Error::custom(PriceError::BadShape))?
        {
            PriceWire::Text(text) if text == "unknown" => Ok(Self::Unknown),
            PriceWire::Text(_) => Err(D::Error::custom(PriceError::BadShape)),
            PriceWire::Exact(wire) => {
                Price::exact(wire.unit, &wire.value).map_err(D::Error::custom)
            }
        }
    }
}

/// No definite answer, with what was and was not established.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Residual {
    pub cause: ResidualCause,
    /// Parts of the question the operation declined to answer, by name.
    pub scope_refused: Vec<String>,
    /// Parts that were established before the run ended.
    pub scope_not_refused: Vec<String>,
    pub price: Price,
    /// A record reference for replay; `None` until an execution record exists.
    pub replay_ref: Option<String>,
    /// Evidence or resources that would change the answer.
    pub would_change: Vec<String>,
}

/// The total outcome of one context operation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ContextOutcome<R> {
    Resolved { result: R },
    Residual { residual: Residual },
    Refused { code: String, scope: String },
    Stopped { by: String, at_step: u64 },
}

impl<R> ContextOutcome<R> {
    pub fn class(&self) -> OutcomeClass {
        match self {
            Self::Resolved { .. } => OutcomeClass::Resolved,
            Self::Residual { residual } => OutcomeClass::Residual(residual.cause),
            Self::Refused { .. } => OutcomeClass::Refused,
            Self::Stopped { .. } => OutcomeClass::Stopped,
        }
    }
}

/// The class of an outcome, as `outcome_map.md` names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OutcomeClass {
    Resolved,
    Residual(ResidualCause),
    Refused,
    Stopped,
}

impl OutcomeClass {
    /// Parse a variant cell of `outcome_map.md` (`Resolved{Infeasible}`,
    /// `Residual{Time}`, `Refused{code}`, `Stopped{by: operator}`, `Resolved`).
    pub fn parse_map_variant(text: &str) -> Option<Self> {
        let (head, inner) = match text.split_once('{') {
            Some((head, rest)) => (head, Some(rest.strip_suffix('}')?)),
            None => (text, None),
        };
        match head {
            "Resolved" => Some(Self::Resolved),
            "Refused" => Some(Self::Refused),
            "Stopped" => Some(Self::Stopped),
            "Residual" => {
                let inner = inner?;
                ResidualCause::ALL
                    .into_iter()
                    .find(|c| c.map_name() == inner)
                    .map(Self::Residual)
            }
            _ => None,
        }
    }
}

/// One row of the outcome map: a source vocabulary, a label and its variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutcomeRow {
    pub source: &'static str,
    pub label: &'static str,
    pub variant: &'static str,
}

const fn row(source: &'static str, label: &'static str, variant: &'static str) -> OutcomeRow {
    OutcomeRow {
        source,
        label,
        variant,
    }
}

/// Source vocabularies, as the section headings of `outcome_map.md` begin.
pub const SOURCE_P4: &str = "P4 observation cost";
pub const SOURCE_WOLAND: &str = "Woland research_loop Disposition";
pub const SOURCE_P1: &str = "WDP P1 termination labels";
pub const SOURCE_MULTIPATH: &str = "multipath_iterator TerminalKind";

/// Every terminal label mapped to exactly one variant (decision D3).
pub const OUTCOME_MAP: &[OutcomeRow] = &[
    row(SOURCE_P4, "feasible solve", "Resolved{Feasible}"),
    row(SOURCE_P4, "infeasible", "Resolved{Infeasible}"),
    row(SOURCE_P4, "CapExceeded", "Refused{CapExceeded}"),
    row(SOURCE_P4, "malformed input", "Refused{code}"),
    row(
        SOURCE_P4,
        "a limit the operation cannot enforce",
        "Refused{LIMIT_UNSUPPORTED}",
    ),
    row(SOURCE_P4, "verify: VERIFIED", "Resolved{Verified}"),
    row(SOURCE_P4, "verify: INPUT_MISMATCH", "Resolved{Rejected}"),
    row(
        SOURCE_P4,
        "verify: INVALID_CERTIFICATE",
        "Resolved{Rejected}",
    ),
    row(SOURCE_WOLAND, "Verified", "Resolved"),
    row(
        SOURCE_WOLAND,
        "VerifiedWithResiduals",
        "Residual{NoKnownAnswer}",
    ),
    row(
        SOURCE_WOLAND,
        "StabilizedSurvivor",
        "Residual{NoKnownAnswer}",
    ),
    row(
        SOURCE_WOLAND,
        "NeedsExternalOracle",
        "Residual{NoKnownAnswer}",
    ),
    row(SOURCE_WOLAND, "RepairNextRound", "Residual{Compute}"),
    row(SOURCE_WOLAND, "InvalidateAndRecheck", "Residual{Compute}"),
    row(SOURCE_WOLAND, "InfrastructureFailure", "Residual{Compute}"),
    row(
        SOURCE_WOLAND,
        "BlockedByEvidence",
        "Residual{NoKnownAnswer}",
    ),
    row(SOURCE_WOLAND, "Refused", "Refused"),
    row(SOURCE_WOLAND, "OpenObstruction", "Residual{NoKnownAnswer}"),
    row(SOURCE_WOLAND, "BudgetExhausted", "Residual{Compute}"),
    row(SOURCE_WOLAND, "HumanStopped", "Stopped{by: operator}"),
    row(SOURCE_WOLAND, "TimeExhausted", "Residual{Time}"),
    row(SOURCE_P1, "ResolvedWithinBudget", "Resolved"),
    row(SOURCE_P1, "Impossible", "Resolved{Impossible}"),
    row(
        SOURCE_P1,
        "LosingInDeclaredArena",
        "Resolved{LosingInDeclaredArena}",
    ),
    row(SOURCE_P1, "RefusedCertificate", "Resolved{Rejected}"),
    row(SOURCE_P1, "Refused", "Refused"),
    row(SOURCE_P1, "Exhausted", "Residual{Compute}"),
    row(SOURCE_P1, "Stalled", "Residual{NoKnownAnswer}"),
    row(SOURCE_P1, "UndeterminedBudget", "Residual{Compute}"),
    row(SOURCE_MULTIPATH, "ExactRepair", "Resolved"),
    row(
        SOURCE_MULTIPATH,
        "StabilizedSurvivor",
        "Residual{NoKnownAnswer}",
    ),
    row(
        SOURCE_MULTIPATH,
        "OpenObstruction",
        "Residual{NoKnownAnswer}",
    ),
    row(
        SOURCE_MULTIPATH,
        "DetectorInadequate",
        "Residual{NoKnownAnswer}",
    ),
    row(SOURCE_MULTIPATH, "NoRule", "Residual{NoKnownAnswer}"),
    row(SOURCE_MULTIPATH, "RequiresLift", "Residual{NoKnownAnswer}"),
    row(SOURCE_MULTIPATH, "Refused", "Refused"),
    row(SOURCE_MULTIPATH, "BudgetExhausted", "Residual{Compute}"),
    row(SOURCE_MULTIPATH, "Cancelled", "Stopped"),
];

/// The class a label maps to, or `None` for a label the map does not hold.
pub fn classify(source: &str, label: &str) -> Option<OutcomeClass> {
    OUTCOME_MAP
        .iter()
        .find(|r| r.source == source && r.label == label)
        .and_then(|r| OutcomeClass::parse_map_variant(r.variant))
}

#[cfg(test)]
mod rational_normalization_ownership {
    use super::*;

    #[test]
    fn exact_price_text_keeps_unit_errors_and_wire_contract() {
        for text in ["0", "17", "7/3"] {
            let price = Price::exact(PriceUnit::InstrumentCost, text).unwrap();
            let wire = serde_json::json!({"unit": "instrument_cost", "value": text});
            assert_eq!(serde_json::to_value(&price).unwrap(), wire);
            assert_eq!(serde_json::from_value::<Price>(wire).unwrap(), price);
        }
        for bad in [
            "2/4", "0/7", "1/1", "1/0", "1/-3", "01/3", "1/3/5", "1.5", "１/3",
        ] {
            assert_eq!(
                Price::exact(PriceUnit::InstrumentCost, bad),
                Err(PriceError::NotCanonicalRational)
            );
        }
        assert_eq!(
            Price::exact(PriceUnit::WorkUnits, "1/3"),
            Err(PriceError::NotCanonicalInteger(PriceUnit::WorkUnits))
        );
        assert_eq!(
            Price::exact(PriceUnit::Microusd, "-1"),
            Err(PriceError::NotCanonicalInteger(PriceUnit::Microusd))
        );
    }

    #[test]
    fn exact_results_remain_broader_than_supplied_price_inputs() {
        assert!(Price::exact(PriceUnit::InstrumentCost, "1/16777216").is_ok());
        assert!(matches!(
            Price::admit(PriceUnit::InstrumentCost, "1/16777216"),
            Err(PriceError::Domain(
                crate::exact_domain::DomainError::FloatShaped { .. }
            ))
        ));
        let huge = format!("1/{}", num_bigint::BigUint::from(1u8) << 300usize);
        assert!(Price::exact(PriceUnit::InstrumentCost, &huge).is_ok());
        assert!(matches!(
            Price::admit(PriceUnit::InstrumentCost, &huge),
            Err(PriceError::Domain(
                crate::exact_domain::DomainError::OutOfDomain { .. }
            ))
        ));
        assert!(Price::exact(PriceUnit::InstrumentCost, &"9".repeat(MAX_PRICE_TEXT)).is_ok());
        for unit in [
            PriceUnit::InstrumentCost,
            PriceUnit::WorkUnits,
            PriceUnit::Microusd,
        ] {
            assert_eq!(
                Price::exact(unit, &"/".repeat(MAX_PRICE_TEXT + 1)),
                Err(PriceError::TooLong)
            );
        }
    }
}
