//! WDP / OBNF witness micro-kernel (NF-IR layer 1). Ports `normal_forms/ir_kernel.py`.
//!
//! A kernel is the triple (carrier X, collapse map F: X -> Y, protected law L).
//! [`evaluate_nf_kernel`] checks the level 00 admitted cut (support floor,
//! irreflexivity, witnessed distinctions), then relativizes collisions under F
//! to L, extracting a minimal two-row counterexample when L fails, and routes
//! admissible lossy collisions to Quarantine with a sealed loss ledger.
//!
//! Row values are `serde_json::Value` compared with Python `==`
//! ([`crate::cochain::pyval::py_eq`], so `1 == 1.0 == True`). The Python code
//! keys dictionaries by tuples of row values; here those lookups are linear
//! scans under the same equality, which agrees with Python for every hashable
//! value (Python would raise `TypeError` for list or dict values; the scan
//! simply compares them).
//!
//! AuthorityEffect: None. certified_implies_authorized: false.

use serde_json::Value;

use crate::cochain::pyval::{py_eq, py_repr, py_str, str_list_repr};
use crate::composition::{build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger, CODA_MUR_TRIGGER_ID};
use crate::domain::relational::FunctionalDependency;

/// One carrier row (a Python `Mapping[str, Any]`).
pub type Row = serde_json::Map<String, Value>;

/// The `collapsed_image` slot of a witness: Python stores `None`, a tuple of
/// row values, or a marker string such as `"<missing_attribute>"`.
#[derive(Clone, Debug)]
pub enum CollapsedImage {
    None,
    Tuple(Vec<Value>),
    Marker(String),
}

impl PartialEq for CollapsedImage {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (CollapsedImage::None, CollapsedImage::None) => true,
            (CollapsedImage::Tuple(a), CollapsedImage::Tuple(b)) => values_eq(a, b),
            (CollapsedImage::Marker(a), CollapsedImage::Marker(b)) => a == b,
            _ => false,
        }
    }
}

impl CollapsedImage {
    /// Python `str()` of the slot, as the f-strings render it.
    pub fn py_str(&self) -> String {
        match self {
            CollapsedImage::None => "None".to_string(),
            CollapsedImage::Tuple(items) => tuple_repr(&items.iter().map(py_repr).collect::<Vec<_>>()),
            CollapsedImage::Marker(s) => s.clone(),
        }
    }

    /// Python `repr()` of the slot.
    pub fn py_repr(&self) -> String {
        match self {
            CollapsedImage::Marker(s) => crate::cochain::pyval::str_repr(s),
            other => other.py_str(),
        }
    }
}

/// Minimal two-element constructive witness for a distinction, collision or violation.
#[derive(Clone, Debug)]
pub struct ConstructiveWitnessPair {
    pub left_id: String,
    pub right_id: String,
    pub witness_kind: String,
    pub feature: String,
    pub left_value: Value,
    pub right_value: Value,
    pub collapsed_image: CollapsedImage,
}

impl PartialEq for ConstructiveWitnessPair {
    /// Dataclass equality, with Python `==` on the carried values.
    fn eq(&self, o: &Self) -> bool {
        self.left_id == o.left_id
            && self.right_id == o.right_id
            && self.witness_kind == o.witness_kind
            && self.feature == o.feature
            && py_eq(&self.left_value, &o.left_value)
            && py_eq(&self.right_value, &o.right_value)
            && self.collapsed_image == o.collapsed_image
    }
}

/// How the protected law is read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawMode {
    /// `"functional_dependency"`: collisions under F must agree on L.
    FunctionalDependency,
    /// `"representation_transport"`: CODA_MUR projection keeping L injective.
    RepresentationTransport,
    /// Any other mode string; the kernel evaluates it as a functional dependency.
    Other(String),
}

impl LawMode {
    /// The Python mode string.
    pub fn as_str(&self) -> &str {
        match self {
            LawMode::FunctionalDependency => "functional_dependency",
            LawMode::RepresentationTransport => "representation_transport",
            LawMode::Other(s) => s,
        }
    }
}

/// Declarative (carrier, collapse map, protected law) kernel specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NFKernelSpec {
    pub contract_id: String,
    pub key_field: String,
    pub distinction_fields: Vec<String>,
    pub collapse_fields: Vec<String>,
    pub protected_law_fields: Vec<String>,
    pub law_mode: LawMode,
    pub require_support_floor: bool,
    pub require_loss_ledger_on_admissible_collision: bool,
    pub require_irreflexivity_declaration: bool,
    pub require_protected_law_declaration: bool,
}

fn strings<S: AsRef<str>>(items: &[S]) -> Vec<String> {
    items.iter().map(|s| s.as_ref().to_string()).collect()
}

impl NFKernelSpec {
    /// A spec with the Python defaults: functional dependency mode, support
    /// floor required, no loss ledger, both declarations required.
    pub fn new<S: AsRef<str>>(
        contract_id: &str,
        key_field: &str,
        distinction_fields: &[S],
        collapse_fields: &[S],
        protected_law_fields: &[S],
    ) -> Self {
        NFKernelSpec {
            contract_id: contract_id.to_string(),
            key_field: key_field.to_string(),
            distinction_fields: strings(distinction_fields),
            collapse_fields: strings(collapse_fields),
            protected_law_fields: strings(protected_law_fields),
            law_mode: LawMode::FunctionalDependency,
            require_support_floor: true,
            require_loss_ledger_on_admissible_collision: false,
            require_irreflexivity_declaration: true,
            require_protected_law_declaration: true,
        }
    }
}

/// Deterministic receipt emitted by [`evaluate_nf_kernel`].
#[derive(Clone, Debug, PartialEq)]
pub struct KernelEvaluationReceipt {
    pub contract_id: String,
    pub carrier_size: usize,
    pub admitted_cut_ok: bool,
    pub distinction_witnesses: Vec<ConstructiveWitnessPair>,
    pub admissible_collisions: Vec<ConstructiveWitnessPair>,
    pub obstructed_collisions: Vec<ConstructiveWitnessPair>,
    pub minimal_counterexample: Option<ConstructiveWitnessPair>,
    pub loss_ledger: Option<LossLedger>,
    pub local_terminal: String,
    pub canonical_terminal: String,
    pub admitted: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub certified_implies_authorized: bool,
    pub reason: String,
}

/// Python `repr(tuple_of_already_rendered_items)`, with the one-element comma.
pub(crate) fn tuple_repr(parts: &[String]) -> String {
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

/// Python `repr(tuple_of_str)`.
pub(crate) fn str_tuple_repr(items: &[String]) -> String {
    tuple_repr(&items.iter().map(|s| crate::cochain::pyval::str_repr(s)).collect::<Vec<_>>())
}

/// Python `repr(list_of_str)`.
pub(crate) fn str_list(items: &[String]) -> String {
    str_list_repr(items)
}

fn values_eq(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| py_eq(x, y))
}

fn get(row: &Row, key: &str) -> Value {
    row.get(key).cloned().unwrap_or(Value::Null)
}

fn row_id(row: &Row, key_field: &str, fallback_idx: usize) -> String {
    match row.get(key_field) {
        Some(v) if !v.is_null() => py_str(v),
        _ => format!("row_{fallback_idx}"),
    }
}

fn witness(
    left_id: &str,
    right_id: &str,
    kind: &str,
    feature: &str,
    left_value: Value,
    right_value: Value,
    collapsed_image: CollapsedImage,
) -> ConstructiveWitnessPair {
    ConstructiveWitnessPair {
        left_id: left_id.to_string(),
        right_id: right_id.to_string(),
        witness_kind: kind.to_string(),
        feature: feature.to_string(),
        left_value,
        right_value,
        collapsed_image,
    }
}

struct Outcome {
    admitted_cut_ok: bool,
    distinction_witnesses: Vec<ConstructiveWitnessPair>,
    admissible_collisions: Vec<ConstructiveWitnessPair>,
    obstructed_collisions: Vec<ConstructiveWitnessPair>,
    minimal_counterexample: Option<ConstructiveWitnessPair>,
    loss_ledger: Option<LossLedger>,
    local_terminal: &'static str,
    canonical_terminal: &'static str,
    ok: bool,
    reason: String,
}

fn receipt(spec: &NFKernelSpec, n: usize, o: Outcome) -> KernelEvaluationReceipt {
    KernelEvaluationReceipt {
        contract_id: spec.contract_id.clone(),
        carrier_size: n,
        admitted_cut_ok: o.admitted_cut_ok,
        distinction_witnesses: o.distinction_witnesses,
        admissible_collisions: o.admissible_collisions,
        obstructed_collisions: o.obstructed_collisions,
        minimal_counterexample: o.minimal_counterexample,
        loss_ledger: o.loss_ledger,
        local_terminal: o.local_terminal.to_string(),
        canonical_terminal: o.canonical_terminal.to_string(),
        admitted: o.ok,
        certified: o.ok,
        authorized: false,
        authority_effect: "None".to_string(),
        certified_implies_authorized: false,
        reason: o.reason,
    }
}

/// A single-witness refusal or rejection.
#[allow(clippy::too_many_arguments)]
fn blocked(
    spec: &NFKernelSpec,
    n: usize,
    cut_ok: bool,
    distinctions: Vec<ConstructiveWitnessPair>,
    cx: ConstructiveWitnessPair,
    local: &'static str,
    canonical: &'static str,
    reason: String,
) -> KernelEvaluationReceipt {
    receipt(
        spec,
        n,
        Outcome {
            admitted_cut_ok: cut_ok,
            distinction_witnesses: distinctions,
            admissible_collisions: Vec::new(),
            obstructed_collisions: vec![cx.clone()],
            minimal_counterexample: Some(cx),
            loss_ledger: None,
            local_terminal: local,
            canonical_terminal: canonical,
            ok: false,
            reason,
        },
    )
}

/// [`evaluate_nf_kernel_with`] with no asserted pairs and irreflexivity declared.
pub fn evaluate_nf_kernel(spec: &NFKernelSpec, carrier_rows: &[Row]) -> KernelEvaluationReceipt {
    evaluate_nf_kernel_with(spec, carrier_rows, None, true)
}

/// Evaluates a kernel spec on a finite carrier and extracts minimal witnesses
/// (Python `evaluate_nf_kernel(spec, rows, asserted_pairs, irreflexivity_declared)`).
pub fn evaluate_nf_kernel_with(
    spec: &NFKernelSpec,
    carrier_rows: &[Row],
    asserted_pairs: Option<&[(String, String)]>,
    irreflexivity_declared: bool,
) -> KernelEvaluationReceipt {
    let n = carrier_rows.len();
    let row_ids: Vec<String> = carrier_rows.iter().enumerate().map(|(i, r)| row_id(r, &spec.key_field, i)).collect();
    // Python dict: a later row with the same name replaces the earlier one.
    let lookup = |name: &str| -> Option<&Row> {
        row_ids.iter().zip(carrier_rows).rev().find(|(rid, _)| rid.as_str() == name).map(|(_, r)| r)
    };
    let empty = Row::new();
    let first_or = |fallback: &str| row_ids.first().cloned().unwrap_or_else(|| fallback.to_string());

    // 1. Support floor.
    if spec.require_support_floor && n < 2 {
        let only = first_or("<empty_carrier>");
        let cx = witness(&only, &only, "subsingleton_carrier", &spec.key_field, Value::String(only.clone()), Value::Null, CollapsedImage::None);
        return blocked(
            spec,
            n,
            false,
            Vec::new(),
            cx,
            "SubsingletonCollapseRefusal",
            "Refuse",
            format!("Support floor failed: carrier has {n} element(s); kernel requires |X| >= 2."),
        );
    }

    // 2. Irreflexivity declaration.
    if spec.require_irreflexivity_declaration && !irreflexivity_declared {
        let first = first_or("<undeclared>");
        let cx = witness(
            &first,
            &first,
            "undeclared_irreflexivity",
            &spec.key_field,
            Value::String(first.clone()),
            Value::String(first.clone()),
            CollapsedImage::None,
        );
        return blocked(
            spec,
            n,
            false,
            Vec::new(),
            cx,
            "RequireIrreflexivityDeclaration",
            "Refuse",
            "Irreflexivity law must be declared before asserting distinctions.".to_string(),
        );
    }

    // 3. Level 00 distinctions with witness multiplicity erased.
    let candidate_pairs: Vec<(String, String)> = match asserted_pairs {
        Some(p) => p.to_vec(),
        None => {
            let mut out = Vec::new();
            for i in 0..n {
                for j in (i + 1)..n {
                    out.push((row_ids[i].clone(), row_ids[j].clone()));
                }
            }
            out
        }
    };

    let mut distinctions: Vec<ConstructiveWitnessPair> = Vec::new();
    let mut seen_pairs: Vec<(String, String)> = Vec::new();
    for (left_id, right_id) in &candidate_pairs {
        if left_id == right_id {
            let cx = witness(
                left_id,
                right_id,
                "self_difference",
                &spec.key_field,
                Value::String(left_id.clone()),
                Value::String(right_id.clone()),
                CollapsedImage::None,
            );
            return blocked(
                spec,
                n,
                false,
                distinctions,
                cx,
                "IrreflexivityViolation",
                "Reject",
                format!("Term '{left_id}' asserted distinct from itself; violates irreflexivity."),
            );
        }
        let left_row = lookup(left_id).unwrap_or(&empty);
        let right_row = lookup(right_id).unwrap_or(&empty);
        let differing = spec.distinction_fields.iter().find(|f| match (left_row.get(*f), right_row.get(*f)) {
            (Some(a), Some(b)) => !py_eq(a, b),
            _ => false,
        });
        let Some(feat) = differing else {
            if asserted_pairs.is_some() {
                let probe = spec.distinction_fields.first().unwrap_or(&spec.key_field);
                let cx = witness(
                    left_id,
                    right_id,
                    "ghost_distinction",
                    probe,
                    get(left_row, probe),
                    get(right_row, probe),
                    CollapsedImage::None,
                );
                return blocked(
                    spec,
                    n,
                    false,
                    distinctions,
                    cx,
                    "GhostDistinctionViolation",
                    "Reject",
                    format!(
                        "Asserted distinction ({left_id}, {right_id}) has zero witnessing differences across {}.",
                        str_tuple_repr(&spec.distinction_fields)
                    ),
                );
            }
            continue;
        };
        let norm = if left_id <= right_id {
            (left_id.clone(), right_id.clone())
        } else {
            (right_id.clone(), left_id.clone())
        };
        if !seen_pairs.contains(&norm) {
            seen_pairs.push(norm);
            distinctions.push(witness(
                left_id,
                right_id,
                "distinction",
                feat,
                get(left_row, feat),
                get(right_row, feat),
                CollapsedImage::None,
            ));
        }
    }

    // 4. Protected law declaration (OBNF).
    if spec.require_protected_law_declaration && spec.protected_law_fields.is_empty() {
        let first = first_or("<unrelativized>");
        let cx = witness(
            &first,
            &first,
            "unrelativized_obstruction",
            "<missing_protected_law>",
            Value::Null,
            Value::Null,
            CollapsedImage::None,
        );
        return blocked(
            spec,
            n,
            true,
            distinctions,
            cx,
            "RequireProtectedLawDeclaration",
            "Refuse",
            "OBNF requires an explicit protected_law_fields declaration to relativize collisions.".to_string(),
        );
    }

    if spec.law_mode == LawMode::RepresentationTransport {
        return evaluate_transport(spec, carrier_rows, &row_ids, distinctions);
    }
    evaluate_functional(spec, carrier_rows, &row_ids, distinctions)
}

fn evaluate_transport(
    spec: &NFKernelSpec,
    carrier_rows: &[Row],
    row_ids: &[String],
    distinctions: Vec<ConstructiveWitnessPair>,
) -> KernelEvaluationReceipt {
    let n = carrier_rows.len();
    let prot = &spec.protected_law_fields;

    if let Some(bad_pf) = prot.iter().find(|pf| !spec.collapse_fields.contains(pf)) {
        let first = row_ids.first().cloned().unwrap_or_else(|| "<row_0>".to_string());
        let second = row_ids.get(1).cloned().unwrap_or_else(|| first.clone());
        let left_value = carrier_rows.first().map(|r| get(r, bad_pf)).unwrap_or(Value::Null);
        let cx = witness(
            &first,
            &second,
            "obstructed_collision",
            bad_pf,
            left_value,
            Value::Null,
            CollapsedImage::Marker("<dropped_protected_field>".to_string()),
        );
        return blocked(
            spec,
            n,
            true,
            distinctions,
            cx,
            "TransportViolation",
            "Reject",
            format!(
                "Protected field '{bad_pf}' was dropped from target projection {}.",
                str_tuple_repr(&spec.collapse_fields)
            ),
        );
    }

    let mut obstructed: Vec<ConstructiveWitnessPair> = Vec::new();
    let mut seen_sig: Vec<(Vec<Value>, usize)> = Vec::new();
    for (idx, (rid, row)) in row_ids.iter().zip(carrier_rows).enumerate() {
        for pf in prot {
            if row.get(pf).is_none_or(Value::is_null) {
                let cx = witness(
                    rid,
                    rid,
                    "obstructed_collision",
                    pf,
                    get(row, pf),
                    Value::Null,
                    CollapsedImage::Marker("<null_protected_field>".to_string()),
                );
                return blocked(
                    spec,
                    n,
                    true,
                    distinctions,
                    cx,
                    "TransportViolation",
                    "Reject",
                    format!("Row '{rid}' is missing or has null protected field '{pf}'."),
                );
            }
        }
        let sig: Vec<Value> = prot.iter().map(|pf| get(row, pf)).collect();
        match seen_sig.iter().find(|(s, _)| values_eq(s, &sig)) {
            Some((_, prev_idx)) => {
                let prev_id = &row_ids[*prev_idx];
                if prev_id != rid {
                    let prev_row = &carrier_rows[*prev_idx];
                    obstructed.push(witness(
                        prev_id,
                        rid,
                        "obstructed_collision",
                        &prot[0],
                        get(prev_row, &prot[0]),
                        get(row, &prot[0]),
                        CollapsedImage::Tuple(sig),
                    ));
                }
            }
            None => seen_sig.push((sig, idx)),
        }
    }

    if let Some(first_cx) = obstructed.first().cloned() {
        let reason = format!(
            "Protected determinant collision between '{}' and '{}' on {}.",
            first_cx.left_id,
            first_cx.right_id,
            str_tuple_repr(prot)
        );
        return receipt(
            spec,
            n,
            Outcome {
                admitted_cut_ok: true,
                distinction_witnesses: distinctions,
                admissible_collisions: Vec::new(),
                obstructed_collisions: obstructed,
                minimal_counterexample: Some(first_cx),
                loss_ledger: None,
                local_terminal: "TransportViolation",
                canonical_terminal: "Reject",
                ok: false,
                reason,
            },
        );
    }

    let mut erased: Vec<String> =
        spec.distinction_fields.iter().filter(|f| !spec.collapse_fields.contains(f)).cloned().collect();
    erased.sort();
    erased.dedup();
    let non_prot: Vec<&String> = spec.collapse_fields.iter().filter(|f| !prot.contains(f)).collect();

    let mut admissible: Vec<ConstructiveWitnessPair> = Vec::new();
    if !non_prot.is_empty() {
        let mut seen_nk: Vec<(Vec<Value>, String)> = Vec::new();
        for (rid, row) in row_ids.iter().zip(carrier_rows) {
            let sig: Vec<Value> = non_prot.iter().map(|f| get(row, f)).collect();
            let pos = seen_nk.iter().position(|(s, _)| values_eq(s, &sig));
            match pos {
                Some(p) if seen_nk[p].1 != *rid => {
                    let feat = non_prot[0];
                    admissible.push(witness(
                        &seen_nk[p].1,
                        rid,
                        "admissible_collision",
                        feat,
                        get(row, feat),
                        get(row, feat),
                        CollapsedImage::Tuple(sig),
                    ));
                }
                Some(p) => seen_nk[p].1 = rid.clone(),
                None => seen_nk.push((sig, rid.clone())),
            }
        }
    }

    if let Some(first_erased) = erased.first() {
        if admissible.is_empty() && n >= 2 {
            admissible.push(witness(
                &row_ids[0],
                &row_ids[1],
                "admissible_collision",
                first_erased,
                get(&carrier_rows[0], first_erased),
                get(&carrier_rows[1], first_erased),
                CollapsedImage::Marker("<erased_attribute_quotient>".to_string()),
            ));
        }
        if spec.require_loss_ledger_on_admissible_collision {
            let ledger = build_sealed_loss_ledger(&erased, carrier_rows, &spec.key_field, CODA_MUR_TRIGGER_ID);
            // The ledger was just sealed, so the check only fails on a broken builder.
            let ok_seal = matches!(verify_loss_ledger_integrity(&ledger), Ok((true, _)));
            return receipt(
                spec,
                n,
                Outcome {
                    admitted_cut_ok: true,
                    distinction_witnesses: distinctions,
                    admissible_collisions: admissible,
                    obstructed_collisions: Vec::new(),
                    minimal_counterexample: None,
                    loss_ledger: Some(ledger),
                    local_terminal: if ok_seal { "DegradedTransportWithLoss" } else { "TransportViolation" },
                    canonical_terminal: if ok_seal { "Quarantine" } else { "Reject" },
                    ok: ok_seal,
                    reason: format!(
                        "Lossy quotient projection certified with sealed LossLedger over erased attributes {}.",
                        str_list(&erased)
                    ),
                },
            );
        }
    }

    receipt(
        spec,
        n,
        Outcome {
            admitted_cut_ok: true,
            distinction_witnesses: distinctions,
            admissible_collisions: admissible,
            obstructed_collisions: Vec::new(),
            minimal_counterexample: None,
            loss_ledger: None,
            local_terminal: if spec.contract_id == "nf.coda.mur_transport" {
                "TransportOk"
            } else {
                "AcceptAdmissibleCollision"
            },
            canonical_terminal: "Preserve",
            ok: true,
            reason: "Projection preserves all protected determinants with zero unsealed attribute loss.".to_string(),
        },
    )
}

/// `dict.fromkeys(a + b)`: concatenation with first-seen order and no repeats.
pub(crate) fn ordered_union(a: &[String], b: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for c in a.iter().chain(b) {
        if !out.contains(c) {
            out.push(c.clone());
        }
    }
    out
}

fn evaluate_functional(
    spec: &NFKernelSpec,
    carrier_rows: &[Row],
    row_ids: &[String],
    distinctions: Vec<ConstructiveWitnessPair>,
) -> KernelEvaluationReceipt {
    let n = carrier_rows.len();
    let required = ordered_union(&spec.collapse_fields, &spec.protected_law_fields);
    for (rid, row) in row_ids.iter().zip(carrier_rows) {
        for col in &required {
            if row.get(col).is_none_or(Value::is_null) {
                let cx = witness(
                    rid,
                    rid,
                    "obstructed_collision",
                    col,
                    Value::Null,
                    Value::Null,
                    CollapsedImage::Marker("<missing_attribute>".to_string()),
                );
                return blocked(
                    spec,
                    n,
                    true,
                    distinctions,
                    cx,
                    "PromoteToObstruction",
                    "Reject",
                    format!("Row '{rid}' has a missing or null attribute '{col}' required by kernel law."),
                );
            }
        }
    }

    let image = |r: &Row| -> Vec<Value> { spec.collapse_fields.iter().map(|c| get(r, c)).collect() };
    let mut admissible = Vec::new();
    let mut obstructed = Vec::new();
    for i in 0..n {
        let r_i = &carrier_rows[i];
        let img_i = image(r_i);
        for j in (i + 1)..n {
            let r_j = &carrier_rows[j];
            if !values_eq(&img_i, &image(r_j)) {
                continue;
            }
            let violating =
                spec.protected_law_fields.iter().find(|pf| !py_eq(&get(r_i, pf), &get(r_j, pf)));
            if let Some(pf) = violating {
                obstructed.push(witness(
                    &row_ids[i],
                    &row_ids[j],
                    "obstructed_collision",
                    pf,
                    get(r_i, pf),
                    get(r_j, pf),
                    CollapsedImage::Tuple(img_i.clone()),
                ));
            } else {
                let diff = spec
                    .distinction_fields
                    .iter()
                    .find(|df| !py_eq(&get(r_i, df), &get(r_j, df)))
                    .or(spec.distinction_fields.first())
                    .unwrap_or(&spec.key_field);
                admissible.push(witness(
                    &row_ids[i],
                    &row_ids[j],
                    "admissible_collision",
                    diff,
                    get(r_i, diff),
                    get(r_j, diff),
                    CollapsedImage::Tuple(img_i.clone()),
                ));
            }
        }
    }

    if let Some(cx) = obstructed.first().cloned() {
        let reason = format!(
            "Collision on {}={} between '{}' and '{}' violates protected field '{}': {} != {}.",
            str_tuple_repr(&spec.collapse_fields),
            cx.collapsed_image.py_str(),
            cx.left_id,
            cx.right_id,
            cx.feature,
            py_repr(&cx.left_value),
            py_repr(&cx.right_value)
        );
        return receipt(
            spec,
            n,
            Outcome {
                admitted_cut_ok: true,
                distinction_witnesses: distinctions,
                admissible_collisions: admissible,
                obstructed_collisions: obstructed,
                minimal_counterexample: Some(cx),
                loss_ledger: None,
                local_terminal: "PromoteToObstruction",
                canonical_terminal: "Reject",
                ok: false,
                reason,
            },
        );
    }

    let local = if admissible.is_empty() { "AdmittedCut" } else { "AcceptAdmissibleCollision" };
    receipt(
        spec,
        n,
        Outcome {
            admitted_cut_ok: true,
            distinction_witnesses: distinctions,
            admissible_collisions: admissible,
            obstructed_collisions: Vec::new(),
            minimal_counterexample: None,
            loss_ledger: None,
            local_terminal: local,
            canonical_terminal: "Preserve",
            ok: true,
            reason: "All carrier collisions preserve the declared protected law.".to_string(),
        },
    )
}

/// Lowers a functional dependency X -> Y into a kernel spec: F projects onto
/// sorted X, the protected law is sorted Y, distinctions range over `heading`.
pub fn lower_fd_to_kernel_spec<S: AsRef<str>>(
    fd: &FunctionalDependency,
    key_field: &str,
    heading: &[S],
    contract_id: &str,
    require_support_floor: bool,
) -> NFKernelSpec {
    let det: Vec<String> = fd.determinant.iter().cloned().collect();
    let dep: Vec<String> = fd.dependent.iter().cloned().collect();
    let mut spec = NFKernelSpec::new(contract_id, key_field, &strings(heading), &det, &dep);
    spec.require_support_floor = require_support_floor;
    spec
}

/// Evaluates a family of functional dependencies through lowered specs,
/// returning the first rejecting receipt or the last admitted one. With no
/// dependencies it checks the key against the whole heading.
pub fn evaluate_fds_via_kernel<S: AsRef<str>>(
    rows: &[Row],
    dependencies: &[FunctionalDependency],
    key_field: &str,
    heading: &[S],
    contract_id: &str,
) -> KernelEvaluationReceipt {
    if dependencies.is_empty() {
        let heading = strings(heading);
        let mut spec = NFKernelSpec::new(contract_id, key_field, &heading, &[key_field.to_string()], &heading);
        spec.require_support_floor = false;
        return evaluate_nf_kernel(&spec, rows);
    }
    let mut last = None;
    for fd in dependencies {
        let spec = lower_fd_to_kernel_spec(fd, key_field, heading, contract_id, false);
        let r = evaluate_nf_kernel(&spec, rows);
        if !r.admitted {
            return r;
        }
        last = Some(r);
    }
    last.expect("dependencies is non-empty")
}

/// Lowers a CODA_MUR representation projection into a kernel spec; a loss
/// ledger is required exactly when some source field is erased.
pub fn lower_coda_mur_to_kernel_spec<S: AsRef<str>>(
    source_fields: &[S],
    target_fields: &[S],
    key_field: &str,
    protected_fields: &[S],
    contract_id: &str,
    require_support_floor: bool,
) -> NFKernelSpec {
    let src = strings(source_fields);
    let tgt = strings(target_fields);
    let erased = src.iter().any(|f| !tgt.contains(f));
    let mut spec = NFKernelSpec::new(contract_id, key_field, &src, &tgt, &strings(protected_fields));
    spec.law_mode = LawMode::RepresentationTransport;
    spec.require_support_floor = require_support_floor;
    spec.require_loss_ledger_on_admissible_collision = erased;
    spec
}
