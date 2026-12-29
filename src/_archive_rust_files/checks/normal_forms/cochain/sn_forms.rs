//! S(n) local-route evaluators. They ignore the route map.
//!
//! Ports sn_forms.py: PDNF (witnessed irreflexive differences), RPNF
//! (certified regime fold), SCNF (unique minimizer), the epistemic state form
//! and PVNF (provenance). Fixtures are JSON mappings read with Python
//! semantics; a value of the wrong type raises the TypeError (or ValueError)
//! the Python would raise, returned as `Err`.
//!
//! Python fixtures may key `witness_map` by tuples; JSON keys are strings,
//! so only the string spellings `x,y` and `(x, y)` can match here.

use super::pyval::{py_compare, py_eq, py_float, py_index, py_iter, py_key, py_len, py_str, truthy, CmpOp, PyError};
use serde_json::{Map, Value};

type Fixture = Map<String, Value>;

/// The dictionary a local-route evaluator returns.
#[derive(Clone, Debug, PartialEq)]
pub struct FormOutcome {
    pub local_terminal: String,
    pub reason: String,
    /// The remaining keys of the Python dictionary.
    pub extra: Map<String, Value>,
}

impl FormOutcome {
    pub fn new(local_terminal: &str, reason: impl Into<String>) -> Self {
        FormOutcome { local_terminal: local_terminal.into(), reason: reason.into(), extra: Map::new() }
    }
    pub fn with(mut self, key: &str, value: Value) -> Self {
        self.extra.insert(key.into(), value);
        self
    }
    /// The Python dictionary.
    pub fn to_map(&self) -> Map<String, Value> {
        let mut m = self.extra.clone();
        m.insert("local_terminal".into(), Value::String(self.local_terminal.clone()));
        m.insert("reason".into(), Value::String(self.reason.clone()));
        m
    }
}

/// Signature shared by the S(n) forms and the RPCNF check.
pub type Form = fn(&Fixture, Option<&Map<String, Value>>) -> Result<FormOutcome, PyError>;

fn flag(fixture: &Fixture, key: &str, default: bool) -> bool {
    fixture.get(key).map_or(default, truthy)
}

fn get<'a>(fixture: &'a Fixture, key: &str) -> &'a Value {
    static NULL: Value = Value::Null;
    fixture.get(key).unwrap_or(&NULL)
}

/// `(x, y) in witness_map` and `witness_map[(x, y)]` for a JSON witness map.
fn witness_lookup(witness_map: &Value, x: &Value, y: &Value) -> Result<Option<Value>, PyError> {
    let string_keys = [
        format!("{},{}", py_str(x), py_str(y)),
        format!("{},{}", py_str(y), py_str(x)),
        format!("({}, {})", py_str(x), py_str(y)),
        format!("({}, {})", py_str(y), py_str(x)),
    ];
    match witness_map {
        Value::Object(m) => {
            // Tuple keys are hashed before lookup; a JSON object never holds them.
            py_key(x)?;
            py_key(y)?;
            Ok(string_keys.iter().find_map(|k| m.get(k).cloned()))
        }
        Value::Array(items) => {
            for k in &string_keys {
                if items.iter().any(|item| py_eq(item, &Value::String(k.clone()))) {
                    return Err(PyError::type_error("list indices must be integers or slices, not str"));
                }
            }
            Ok(None)
        }
        Value::String(_) => Err(PyError::type_error("'in <string>' requires string as left operand, not tuple")),
        other => Err(PyError::type_error(format!(
            "argument of type '{}' is not iterable",
            super::pyval::type_name(other)
        ))),
    }
}

/// Witnessed irreflexive differences on a declared carrier.
pub fn evaluate_sn_pdnf(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    let carrier = get(fixture, "carrier");
    if carrier.is_null() || py_len(carrier)? < 2 {
        return Ok(FormOutcome::new(
            "RequireCarrierDeclaration",
            "Carrier must be declared with at least two distinct elements.",
        ));
    }
    if !flag(fixture, "irreflexivity_declared", false) {
        return Ok(FormOutcome::new(
            "RequireIrreflexivityDeclaration",
            "Irreflexivity law must be declared before asserting differences.",
        ));
    }
    let empty_list = Value::Array(Vec::new());
    let asserted_value = fixture.get("asserted_relation").unwrap_or(&empty_list);
    let asserted = py_iter(asserted_value)?;
    let empty_map = Value::Object(Map::new());
    let witness_map = fixture.get("witness_map").unwrap_or(&empty_map);
    let mut pairs = Vec::with_capacity(asserted.len());
    for pair in &asserted {
        let (x, y) = (py_index(pair, 0)?, py_index(pair, 1)?);
        if py_eq(&x, &y) {
            return Ok(FormOutcome::new(
                "RejectSelfDifference",
                format!("Term '{}' asserted different from itself; violates irreflexivity.", py_str(&x)),
            )
            .with("offending_pair", Value::Array(vec![x.clone(), y])));
        }
        pairs.push((x, y));
    }
    for (x, y) in &pairs {
        let count = witness_lookup(witness_map, x, y)?;
        let unwitnessed = match &count {
            None | Some(Value::Null) => true,
            Some(c) => py_compare(c, &Value::from(0), CmpOp::Le)?,
        };
        if unwitnessed {
            return Ok(FormOutcome::new(
                "RejectUnwitnessedAssertion",
                format!("Asserted difference ({}, {}) has no positive witness count.", py_str(x), py_str(y)),
            )
            .with("offending_pair", Value::Array(vec![x.clone(), y.clone()])));
        }
    }
    if !flag(fixture, "scope_declared", true) {
        return Ok(FormOutcome::new("Undetermined", "Scope of search undeclared; minimality cannot be determined."));
    }
    Ok(FormOutcome::new(
        "AcceptWitnessedIrreflexive",
        "Asserted differences are witnessed and irreflexive on declared carrier.",
    )
    .with("carrier_size", Value::from(py_len(carrier)?))
    .with("asserted_pairs_count", Value::from(py_len(asserted_value)?)))
}

/// Certified regime fold along an admitted history.
pub fn evaluate_sn_rpnf(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    if !flag(fixture, "history_declared", true) || get(fixture, "history").is_null() {
        return Ok(FormOutcome::new(
            "RequireHistoryDeclaration",
            "History declaration missing or external state dependence detected.",
        ));
    }
    let history = get(fixture, "history");
    if py_len(history)? == 0 && !flag(fixture, "genesis_quiescent", true) {
        return Ok(FormOutcome::new(
            "Recompute",
            "Non-quiescent genesis produced nonempty regime without history; must recompute.",
        ));
    }
    if flag(fixture, "presentation_only", false) || flag(fixture, "presentation_without_admission", false) {
        return Ok(FormOutcome::new(
            "RejectPresentationAsChange",
            "Datum presented without an admission event cannot alter state.",
        ));
    }
    let target = get(fixture, "target_regime").clone();
    let recomputed = fixture.get("recomputed_regime").cloned().unwrap_or_else(|| target.clone());
    if !flag(fixture, "certified_fold", true) || !py_eq(&target, &recomputed) {
        return Ok(FormOutcome::new("RejectUncertifiedRegime", "Regime assertion uncertified by historical fold.")
            .with("target_regime", target)
            .with("recomputed_regime", recomputed));
    }
    Ok(FormOutcome::new(
        "AcceptCertifiedRegime",
        "Regime certified by deterministic fold along admitted history.",
    )
    .with("history_length", Value::from(py_len(history)?))
    .with("certified_regime", target))
}

/// Unique minimizer under a declared cost measure.
pub fn evaluate_sn_scnf(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    if !flag(fixture, "measure_declared", true) || !truthy(get(fixture, "measure_name")) {
        return Ok(FormOutcome::new(
            "RejectUnmeasuredMinimum",
            "Cheapest separation asserted without declaring order or cost measure.",
        ));
    }
    if flag(fixture, "isomorphism_undeclared", false) || flag(fixture, "grammar_restatement_ambiguous", false) {
        return Ok(FormOutcome::new(
            "RequireMeasureDeclaration",
            "Measure declaration ambiguous under grammar restatement; isomorphism undeclared.",
        ));
    }
    let ratio = get(fixture, "contraction_ratio");
    let obstructed = flag(fixture, "obstruction_present", false) || (!ratio.is_null() && py_float(ratio)? >= 1.0);
    if obstructed {
        return Ok(FormOutcome::new(
            "Escalate",
            format!(
                "Contraction ratio k={} >= 1 or structural obstruction detected; escalated.",
                py_str(ratio)
            ),
        ));
    }
    let tied = flag(fixture, "tie_resolved_arbitrarily", false)
        || py_compare(fixture.get("tied_candidates_count").unwrap_or(&Value::from(0)), &Value::from(1), CmpOp::Gt)?;
    if tied {
        return Ok(FormOutcome::new("RecordTie", "Multiple minimizers achieve equal minimal cost; tie recorded."));
    }
    Ok(FormOutcome::new("AcceptUniqueMinimizer", "Unique minimizer certified under declared measure.")
        .with("measure", get(fixture, "measure_name").clone()))
}

/// Epistemic state: value, authority, cause, freshness, and confidence.
pub fn evaluate_sn_state(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    if flag(fixture, "malformed", false) || !fixture.contains_key("value") {
        return Ok(FormOutcome::new("Refuse", "Malformed epistemic state claim; missing value."));
    }
    let authority = get(fixture, "authority_source");
    if !truthy(authority) || py_eq(authority, &Value::String("unknown".into())) {
        return Ok(FormOutcome::new("AuthorityUnknown", "State claim lacks explicit authority source."));
    }
    let versioned = !get(fixture, "version").is_null()
        && (get(fixture, "causal_context").is_null() || flag(fixture, "has_causal_gap", false));
    if versioned {
        return Ok(FormOutcome::new(
            "CausalGap",
            "Version served without causal context; scalar state flattening detected.",
        ));
    }
    let stale = flag(fixture, "is_stale", false)
        || matches!(get(fixture, "freshness"), Value::Object(f) if f.get("is_stale").is_some_and(truthy));
    if stale {
        return Ok(FormOutcome::new("Stale", "State claim freshness expired; labeled as stale."));
    }
    let confidence = get(fixture, "confidence");
    let default_threshold = Value::from(0.8);
    let threshold = fixture.get("confidence_threshold").unwrap_or(&default_threshold);
    if !confidence.is_null() && py_compare(confidence, threshold, CmpOp::Lt)? {
        return Ok(FormOutcome::new(
            "ConfidenceBelowThreshold",
            format!("State confidence {} below threshold {}.", py_str(confidence), py_str(threshold)),
        ));
    }
    Ok(FormOutcome::new(
        "Accept",
        "Epistemic state carries complete value, version, causal context, freshness, and authority.",
    )
    .with("authority_source", authority.clone()))
}

/// Provenance traced to source facts, or a typed refusal.
pub fn evaluate_sn_pvnf(fixture: &Fixture, _route_map: Option<&Map<String, Value>>) -> Result<FormOutcome, PyError> {
    if flag(fixture, "refusal_requested", false) || !fixture.contains_key("model_version") {
        return Ok(FormOutcome::new("Refuse", "Untyped or uncertified provenance data product."));
    }
    let source_facts = get(fixture, "source_facts");
    if !truthy(source_facts) || py_len(source_facts)? == 0 {
        return Ok(FormOutcome::new(
            "AuthorityHallucinationViolation",
            "Generated answer carries no traceable source facts; authority hallucination.",
        ));
    }
    if flag(fixture, "has_lineage_break", false) || get(fixture, "lineage_parent_ids").is_null() {
        return Ok(FormOutcome::new("LineageLost", "Lineage chain broken or parent references missing."));
    }
    let non_replayable = get(fixture, "non_replayable_steps");
    if truthy(non_replayable) && py_len(non_replayable)? > 0 {
        let n = py_len(non_replayable)?;
        return Ok(FormOutcome::new(
            "NonReplayableFlagged",
            format!("Non-replayable steps present ({n} steps); flagged for escalation."),
        )
        .with("non_replayable_count", Value::from(n)));
    }
    Ok(FormOutcome::new(
        "ProvenanceTraced",
        "Complete provenance chain traced to source facts with deterministic replayability.",
    )
    .with("facts_count", Value::from(py_len(source_facts)?)))
}
