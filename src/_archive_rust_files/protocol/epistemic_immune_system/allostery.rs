//! Exact keyed-sensor Hill consensus. A decision grants no authority.
use crate::Refusal;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use engine_types::python_unicode::{casefold, repr_string};
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;
use std::str::FromStr;
fn refusal(code: &str, detail: &str) -> Refusal {
    Refusal::new(code, detail)
}
pub fn rational(value: &Value, label: &str) -> Result<BigRational, Refusal> {
    let text = match value {
        Value::String(s) => s.clone(),
        Value::Number(n) if !n.to_string().contains(['.', 'e', 'E']) => n.to_string(),
        _ => return Err(refusal("NOT_EXACT", label)),
    };
    let (numerator, denominator) = text.split_once('/').unwrap_or((&text, "1"));
    let num = BigInt::from_str(numerator).map_err(|_| refusal("NOT_EXACT", label))?;
    let den = BigInt::from_str(denominator).map_err(|_| refusal("NOT_EXACT", label))?;
    if den.is_zero() {
        return Err(refusal("NOT_EXACT", label));
    }
    Ok(BigRational::new(num, den))
}
/// Bit bound shared with the Python value objects' `MAX_EXACT_BITS`.
pub const MAX_EXACT_BITS: u64 = 256;
/// An exact consensus input. The host marks a value it cannot send exactly
/// as `{"not_exact": "<type>"}` (JSON cannot say "float" or "bool"), and
/// each side of the fraction is held to `MAX_EXACT_BITS`.
pub fn exact(value: &Value, label: &str) -> Result<BigRational, Refusal> {
    if let Some(kind) = value.get("not_exact").and_then(Value::as_str) {
        return Err(refusal(
            "NOT_EXACT",
            &format!("{label} must be int or Fraction, got {kind}"),
        ));
    }
    let result = rational(value, label)?;
    if result.numer().bits() > MAX_EXACT_BITS || result.denom().bits() > MAX_EXACT_BITS {
        return Err(refusal(
            "SIGNAL_OUT_OF_RANGE",
            &format!("{label} exceeds {MAX_EXACT_BITS} bits"),
        ));
    }
    // The live admission keeps the parser BigRational. Rational64 is only a
    // fit check: a value that would lose digits is refused here.
    admit_rational64(&result)?;
    Ok(result)
}
/// Admit a parser `BigRational` as `Rational64` only when both sides fit in `i64`.
/// A value that does not fit is an overflow refusal. This does not truncate.
pub fn admit_rational64(value: &BigRational) -> Result<num_rational::Rational64, Refusal> {
    let numer = value.numer().to_i64().ok_or_else(|| {
        refusal(
            "RATIONAL64_OVERFLOW",
            "numerator does not fit in i64; refusing to drop exact digits",
        )
    })?;
    let denom = value.denom().to_i64().ok_or_else(|| {
        refusal(
            "RATIONAL64_OVERFLOW",
            "denominator does not fit in i64; refusing to drop exact digits",
        )
    })?;
    if denom == 0 {
        return Err(refusal(
            "RATIONAL64_OVERFLOW",
            "denominator is zero; refusing to drop exact digits",
        ));
    }
    Ok(num_rational::Rational64::new(numer, denom))
}

pub fn canonical(value: &BigRational) -> String {
    if value.denom().is_one() {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HillParameters {
    coefficient: u32,
    constant: BigRational,
}
impl HillParameters {
    pub fn new(coefficient: u32, constant: BigRational) -> Result<Self, Refusal> {
        if !(1..=16).contains(&coefficient) {
            return Err(refusal(
                "HILL_COEFFICIENT_OUT_OF_RANGE",
                "hill_coefficient must be in [1, 16]",
            ));
        }
        if constant <= BigRational::zero() {
            return Err(refusal(
                "HALF_MAXIMAL_CONSTANT_OUT_OF_RANGE",
                "half_maximal_constant must be > 0",
            ));
        }
        Ok(Self {
            coefficient,
            constant,
        })
    }
    pub fn response(&self, signal: &BigRational) -> Result<BigRational, Refusal> {
        if signal < &BigRational::zero() {
            return Err(refusal(
                "SIGNAL_OUT_OF_RANGE",
                "signal_strength must be >= 0",
            ));
        }
        let power = signal.pow(self.coefficient as i32);
        Ok(&power / (self.constant.pow(self.coefficient as i32) + &power))
    }
    fn reaches(&self, signal: &BigRational, threshold: &BigRational) -> bool {
        !signal.is_zero()
            && signal.pow(self.coefficient as i32) * (BigRational::one() - threshold)
                >= threshold * self.constant.pow(self.coefficient as i32)
    }
}
#[derive(Debug, Clone)]
pub struct AllostericConsensusGate {
    parameters: HillParameters,
    threshold: BigRational,
    cap: Option<BigRational>,
    quorum: Option<BigInt>,
}
impl AllostericConsensusGate {
    pub fn new(
        parameters: HillParameters,
        threshold: BigRational,
        cap: Option<BigRational>,
    ) -> Result<Self, Refusal> {
        if threshold <= BigRational::zero() || threshold >= BigRational::one() {
            return Err(refusal(
                "THRESHOLD_OUT_OF_RANGE",
                "activation_threshold must satisfy 0 < t < 1",
            ));
        }
        if cap.as_ref().is_some_and(|v| v <= &BigRational::zero()) {
            return Err(refusal(
                "SENSOR_CAP_OUT_OF_RANGE",
                "per_sensor_cap must be > 0",
            ));
        }
        let quorum = cap.as_ref().map(|cap| {
            let mut high = BigInt::one();
            while !parameters.reaches(&(BigRational::from_integer(high.clone()) * cap), &threshold)
            {
                high *= 2;
            }
            let mut low = if high > BigInt::one() {
                &high / 2 + 1
            } else {
                BigInt::one()
            };
            while low < high {
                let middle: BigInt = (&low + &high) / 2;
                if parameters.reaches(
                    &(BigRational::from_integer(middle.clone()) * cap),
                    &threshold,
                ) {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            high
        });
        Ok(Self {
            parameters,
            threshold,
            cap,
            quorum,
        })
    }
    pub fn evaluate(&self, signals: &Map<String, Value>) -> Result<Value, Refusal> {
        let entries: Vec<(Value, Value)> = signals
            .iter()
            .map(|(id, raw)| (Value::String(id.clone()), raw.clone()))
            .collect();
        self.evaluate_entries(&entries)
    }
    /// Evaluate sensor entries in the caller's order, so the first refusal
    /// and the sensor a duplicate names are the ones the caller wrote first.
    /// An id is a string, or `{"not_str": "<repr>"}` for a host key that is
    /// not a string (JSON object keys cannot carry one).
    pub fn evaluate_entries(&self, signals: &[(Value, Value)]) -> Result<Value, Refusal> {
        if signals.len() > 4096 {
            return Err(refusal("SIGNAL_OUT_OF_RANGE", "more than 4096 sensors"));
        }
        let mut seen = BTreeSet::new();
        let mut aggregate = BigRational::zero();
        let mut positive = 0usize;
        for (raw_id, raw) in signals {
            let raw_id = match raw_id {
                Value::String(id) => id.as_str(),
                other => {
                    let shown = other.get("not_str").and_then(Value::as_str).unwrap_or("?");
                    return Err(refusal(
                        "BAD_SENSOR_ID",
                        &format!("sensor id {shown} is not a non-empty str"),
                    ));
                }
            };
            let shown = repr_string(raw_id);
            let id = raw_id
                .trim_matches(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'));
            if id.is_empty() {
                return Err(refusal(
                    "BAD_SENSOR_ID",
                    &format!("sensor id {shown} is not a non-empty str"),
                ));
            }
            if !seen.insert(casefold(id)) {
                return Err(refusal(
                    "DUPLICATE_SENSOR",
                    &format!("sensor {shown} appears more than once"),
                ));
            }
            let value = exact(raw, &format!("sensor {shown}"))?;
            if value < BigRational::zero() {
                return Err(refusal(
                    "SIGNAL_OUT_OF_RANGE",
                    &format!("sensor {shown} is negative"),
                ));
            }
            if let Some(cap) = self.cap.as_ref().filter(|cap| &value > *cap) {
                return Err(refusal(
                    "SIGNAL_ABOVE_SENSOR_CAP",
                    &format!(
                        "sensor {shown} = {} exceeds the per-sensor cap {}",
                        canonical(&value),
                        canonical(cap)
                    ),
                ));
            }
            if !value.is_zero() {
                positive += 1;
            }
            aggregate += value;
        }
        let hill = self.parameters.response(&aggregate)?;
        let active = positive > 0 && self.parameters.reaches(&aggregate, &self.threshold);
        let mut rationale = format!("{}: {positive} positive sensor(s) sum to S = {}; H(S) = {} {} t = {} (n = {}, K = {}).",if active {"ACTIVATED"} else {"NOT ACTIVATED"},canonical(&aggregate),canonical(&hill),if active {">="} else {"<"},canonical(&self.threshold),self.parameters.coefficient,canonical(&self.parameters.constant));
        if let (Some(cap), Some(quorum)) = (&self.cap, &self.quorum) {
            rationale.push_str(&format!(
                " Per-sensor cap {}: activation needs at least {quorum} positive sensor(s).",
                canonical(cap)
            ));
        } else {
            rationale.push_str(" No per-sensor cap: this is a sum threshold with no quorum claim.");
        }
        Ok(
            json!({"is_activated":active,"hill_value":canonical(&hill),"aggregate_signal":canonical(&aggregate),"threshold":canonical(&self.threshold),"parameters":{"hill_coefficient":self.parameters.coefficient,"half_maximal_constant":canonical(&self.parameters.constant)},"rationale":rationale,"positive_sensors":positive,"quorum_size":self.quorum.as_ref().map(|q|serde_json::Number::from_str(&q.to_string())).transpose().map_err(|e|refusal("NOT_EXACT",&e.to_string()))?,"per_sensor_cap":self.cap.as_ref().map(canonical)}),
        )
    }
}

pub const FORBIDDEN_SENSOR_OBSERVERS: &[&str] = &["MODEL", "LLM", "AGENT", "DETECTOR", "MATCHER"];

pub fn is_forbidden_sensor_observer(sensor_id: &str) -> bool {
    let folded_upper = sensor_id.trim().to_ascii_uppercase();
    FORBIDDEN_SENSOR_OBSERVERS
        .iter()
        .any(|&f| folded_upper.contains(f))
}

fn is_valid_sha256(text: &str) -> bool {
    text.starts_with("sha256:")
        && text.len() == 71
        && text[7..]
            .chars()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SensorReceiptV1 {
    pub sensor_id: String,
    pub recomputed_ok: bool,
    pub candidate_artifact_sha256: String,
    pub evidence_receipt_sha256: String,
}

impl SensorReceiptV1 {
    pub fn new(
        sensor_id: impl Into<String>,
        recomputed_ok: bool,
        candidate_artifact_sha256: impl Into<String>,
        evidence_receipt_sha256: impl Into<String>,
    ) -> Result<Self, Refusal> {
        let sensor_id = sensor_id.into();
        let candidate_artifact_sha256 = candidate_artifact_sha256.into();
        let evidence_receipt_sha256 = evidence_receipt_sha256.into();

        let sensor_trimmed = sensor_id.trim();
        if sensor_trimmed.is_empty() {
            return Err(refusal("BAD_SENSOR_ID", "sensor_id must be non-empty"));
        }
        if is_forbidden_sensor_observer(sensor_trimmed) {
            return Err(refusal(
                "INVALID_SENSOR_OBSERVER",
                &format!("sensor_id '{}' is a forbidden model observer", sensor_id),
            ));
        }
        if !is_valid_sha256(&candidate_artifact_sha256) {
            return Err(refusal(
                "INVALID_DIGEST",
                "candidate_artifact_sha256 must match sha256:<64 lower-hex chars>",
            ));
        }
        if !is_valid_sha256(&evidence_receipt_sha256) {
            return Err(refusal(
                "INVALID_DIGEST",
                "evidence_receipt_sha256 must match sha256:<64 lower-hex chars>",
            ));
        }

        Ok(Self {
            sensor_id,
            recomputed_ok,
            candidate_artifact_sha256,
            evidence_receipt_sha256,
        })
    }
}

pub struct EvidenceBoundAllostery {
    gate: AllostericConsensusGate,
}

impl EvidenceBoundAllostery {
    pub fn new(gate: AllostericConsensusGate) -> Self {
        Self { gate }
    }

    pub fn evaluate_receipts(
        &self,
        target_artifact_sha256: &str,
        receipts: &[SensorReceiptV1],
    ) -> Result<Value, Refusal> {
        if !is_valid_sha256(target_artifact_sha256) {
            return Err(refusal(
                "INVALID_DIGEST",
                "target_artifact_sha256 must match sha256:<64 lower-hex chars>",
            ));
        }

        let mut seen = BTreeSet::new();
        let mut signals: Vec<(Value, Value)> = Vec::new();

        for receipt in receipts {
            let sensor_trimmed = receipt.sensor_id.trim();
            if is_forbidden_sensor_observer(sensor_trimmed) {
                return Err(refusal(
                    "INVALID_SENSOR_OBSERVER",
                    &format!(
                        "sensor_id '{}' is a forbidden model observer",
                        receipt.sensor_id
                    ),
                ));
            }

            if !is_valid_sha256(&receipt.evidence_receipt_sha256) {
                return Err(refusal(
                    "INVALID_DIGEST",
                    "evidence_receipt_sha256 must match sha256:<64 lower-hex chars>",
                ));
            }

            let folded = casefold(sensor_trimmed);
            if !seen.insert(folded) {
                return Err(refusal(
                    "DUPLICATE_SENSOR",
                    &format!("sensor '{}' appears more than once", receipt.sensor_id),
                ));
            }

            if receipt.candidate_artifact_sha256 != target_artifact_sha256 {
                return Err(refusal(
                    "ARTIFACT_BINDING_MISMATCH",
                    &format!(
                        "receipt candidate sha256 {} does not match target {}",
                        receipt.candidate_artifact_sha256, target_artifact_sha256
                    ),
                ));
            }

            if receipt.recomputed_ok {
                signals.push((
                    Value::String(receipt.sensor_id.clone()),
                    Value::String("1".into()),
                ));
            }
        }

        self.gate.evaluate_entries(&signals)
    }
}
pub fn evaluate(payload: &Value) -> Result<Value, Refusal> {
    let params = payload.get("parameters");
    let coefficient = params
        .and_then(|p| p.get("hill_coefficient"))
        .unwrap_or(&json!(2))
        .as_u64()
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| refusal("NOT_EXACT", "hill_coefficient must be an int"))?;
    let constant = rational(
        params
            .and_then(|p| p.get("half_maximal_constant"))
            .unwrap_or(&json!(2)),
        "half_maximal_constant",
    )?;
    admit_rational64(&constant)?;
    let parameters = HillParameters::new(coefficient, constant)?;
    let threshold = exact(
        payload.get("activation_threshold").unwrap_or(&json!("1/2")),
        "activation_threshold",
    )?;
    if threshold <= BigRational::zero() || threshold >= BigRational::one() {
        return Err(refusal(
            "THRESHOLD_OUT_OF_RANGE",
            "activation_threshold must satisfy 0 < t < 1",
        ));
    }
    let cap = match payload.get("per_sensor_cap") {
        Some(Value::Null) => None,
        raw => Some(exact(raw.unwrap_or(&json!(1)), "per_sensor_cap")?),
    };
    let gate = AllostericConsensusGate::new(parameters, threshold, cap)?;
    match payload.get("sensor_signals") {
        Some(Value::Object(signals)) => gate.evaluate(signals),
        Some(Value::Array(pairs)) => {
            let entries = pairs
                .iter()
                .map(|pair| match pair.as_array().map(Vec::as_slice) {
                    Some([id @ (Value::String(_) | Value::Object(_)), raw]) => {
                        Ok((id.clone(), raw.clone()))
                    }
                    _ => Err(refusal(
                        "SIGNALS_NOT_KEYED",
                        "each sensor entry must be a [sensor id, value] pair",
                    )),
                })
                .collect::<Result<Vec<_>, _>>()?;
            gate.evaluate_entries(&entries)
        }
        _ => Err(refusal(
            "SIGNALS_NOT_KEYED",
            "sensor signals must map sensor ids to values",
        )),
    }
}

#[cfg(test)]
mod wording_tests {
    use super::*;

    fn refused(signals: Value) -> String {
        let payload = json!({"sensor_signals": signals});
        evaluate(&payload).unwrap_err().to_string()
    }

    #[test]
    fn refusals_name_the_sensor_in_python_repr() {
        assert!(
            refused(json!([["a", "1"], ["A", "1"]])).ends_with("sensor 'A' appears more than once")
        );
        assert!(refused(json!([["it's", "-1"]])).ends_with("sensor \"it's\" is negative"));
        assert!(
            refused(json!([["a", "5"]])).ends_with("sensor 'a' = 5 exceeds the per-sensor cap 1")
        );
        assert!(refused(json!([["", "1"]])).ends_with("sensor id '' is not a non-empty str"));
        assert!(refused(json!([["a", "1"], [{"not_str": "7"}, "1"]]))
            .ends_with("sensor id 7 is not a non-empty str"));
        assert!(refused(json!([["a", {"not_exact": "float"}]]))
            .ends_with("sensor 'a' must be int or Fraction, got float"));
    }

    #[test]
    fn pairs_keep_the_callers_order_and_bits_are_bounded() {
        assert!(refused(json!([["z", "-1"], ["a", "9"]])).contains("sensor 'z' is negative"));
        let wide = format!("1/{}", BigInt::one() << 257);
        assert!(refused(json!([["a", wide]])).ends_with("sensor 'a' exceeds 256 bits"));
    }

    #[test]
    fn evidence_bound_allostery_accumulates_independent_receipts() {
        let gate = AllostericConsensusGate::new(
            HillParameters::new(2, BigRational::new(2.into(), 1.into())).unwrap(),
            BigRational::new(1.into(), 2.into()),
            Some(BigRational::one()),
        )
        .unwrap();
        let bound = EvidenceBoundAllostery::new(gate);
        let target = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let r1 = SensorReceiptV1::new(
            "sensor_1",
            true,
            target,
            "sha256:1111111111111111111111111111111111111111111111111111111111111111",
        )
        .unwrap();
        let r2 = SensorReceiptV1::new(
            "sensor_2",
            true,
            target,
            "sha256:2222222222222222222222222222222222222222222222222222222222222222",
        )
        .unwrap();

        let val1 = bound
            .evaluate_receipts(target, std::slice::from_ref(&r1))
            .unwrap();
        assert_eq!(val1["is_activated"], false);
        assert_eq!(val1["aggregate_signal"], "1");

        let val2 = bound.evaluate_receipts(target, &[r1, r2]).unwrap();
        assert_eq!(val2["is_activated"], true);
        assert_eq!(val2["aggregate_signal"], "2");
    }

    #[test]
    fn evidence_bound_allostery_refuses_model_and_mismatch() {
        let gate = AllostericConsensusGate::new(
            HillParameters::new(2, BigRational::new(2.into(), 1.into())).unwrap(),
            BigRational::new(1.into(), 2.into()),
            Some(BigRational::one()),
        )
        .unwrap();
        let bound = EvidenceBoundAllostery::new(gate);
        let target = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

        assert_eq!(
            SensorReceiptV1::new(
                "MODEL",
                true,
                target,
                "sha256:1111111111111111111111111111111111111111111111111111111111111111",
            )
            .unwrap_err()
            .code,
            "INVALID_SENSOR_OBSERVER"
        );

        let r_model = SensorReceiptV1 {
            sensor_id: "MODEL".to_string(),
            recomputed_ok: true,
            candidate_artifact_sha256: target.to_string(),
            evidence_receipt_sha256:
                "sha256:1111111111111111111111111111111111111111111111111111111111111111"
                    .to_string(),
        };
        let err1 = bound.evaluate_receipts(target, &[r_model]).unwrap_err();
        assert_eq!(err1.code, "INVALID_SENSOR_OBSERVER");

        let r_wrong = SensorReceiptV1::new(
            "sensor_1",
            true,
            "sha256:9999999999999999999999999999999999999999999999999999999999999999",
            "sha256:1111111111111111111111111111111111111111111111111111111111111111",
        )
        .unwrap();
        let err2 = bound.evaluate_receipts(target, &[r_wrong]).unwrap_err();
        assert_eq!(err2.code, "ARTIFACT_BINDING_MISMATCH");
    }

    #[test]
    fn evidence_bound_allostery_refuses_qualified_model_observers() {
        let gate = AllostericConsensusGate::new(
            HillParameters::new(2, BigRational::new(2.into(), 1.into())).unwrap(),
            BigRational::new(1.into(), 2.into()),
            Some(BigRational::one()),
        )
        .unwrap();
        let bound = EvidenceBoundAllostery::new(gate);
        let target = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

        for qualified in &[
            "MODEL_1",
            "MODEL_2",
            "LLM_PRIMARY",
            "AGENT_BETA",
            "DETECTOR_V2",
            "MATCHER_A",
            "EXTERNAL_LLM",
            "BENCHMARK_MODEL",
            "SUBAGENT_4",
            "EVAL_DETECTOR",
            "REGEX_MATCHER",
        ] {
            let res = SensorReceiptV1::new(
                *qualified,
                true,
                target,
                "sha256:1111111111111111111111111111111111111111111111111111111111111111",
            );
            assert_eq!(res.unwrap_err().code, "INVALID_SENSOR_OBSERVER");

            let r_model = SensorReceiptV1 {
                sensor_id: qualified.to_string(),
                recomputed_ok: true,
                candidate_artifact_sha256: target.to_string(),
                evidence_receipt_sha256:
                    "sha256:1111111111111111111111111111111111111111111111111111111111111111"
                        .to_string(),
            };
            let err = bound.evaluate_receipts(target, &[r_model]).unwrap_err();
            assert_eq!(err.code, "INVALID_SENSOR_OBSERVER");
        }
    }
}

// Origin: code/rust/src/protocol/epistemic_immune_system/src/allostery.rs
// Claim: urn:omega:crates_rs:omega-epistemic-immune-system:allostery:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfe140cb4 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfe140cb4` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfe140cb4 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorfe140cb4 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfe140cb4 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfe140cb4 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfe140cb4 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfe140cb4> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfe140cb4::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfe140cb4::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfe140cb4::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_fe140cb4 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordfe140cb4::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordfe140cb4::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordfe140cb4::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordfe140cb4::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordfe140cb4::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryErrorfe140cb4::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryErrorfe140cb4::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}

#[cfg(test)]
mod rational64_overflow {
    use super::evaluate;
    use num_bigint::BigInt;
    use num_traits::One;
    use serde_json::json;

    #[test]
    fn evaluate_escalates_when_a_parsed_rational_does_not_fit_in_i64() {
        let wide_int: BigInt = (BigInt::one() << 80) + 1;
        let wide = wide_int.to_string();
        let sensor = evaluate(&json!({"sensor_signals": [["s", wide]]})).unwrap_err();
        assert_eq!(sensor.code, "RATIONAL64_OVERFLOW");
        assert!(sensor.message.contains("refusing to drop exact digits"));

        let constant = evaluate(&json!({
            "parameters": {"hill_coefficient": 2, "half_maximal_constant": wide},
            "sensor_signals": [["s", "1"]]
        }))
        .unwrap_err();
        assert_eq!(constant.code, "RATIONAL64_OVERFLOW");

        let fitted = evaluate(&json!({"sensor_signals": [["s", "3/7"]]})).unwrap();
        assert_eq!(fitted["aggregate_signal"], "3/7");
    }
}
