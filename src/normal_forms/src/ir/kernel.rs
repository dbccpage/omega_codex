//! WDP / OBNF witness micro-kernel (NF-IR layer 1), plus the finite
//! kernel-refinement decoder (`decode_from_finite`, `NF-16`).
//!
//! Ported from `atlas/ANA-057-NORMAL-FORMS/code/python/normal_forms/ir_kernel.py`
//! and aligned with `code/rust/checks/normal_forms/ir/kernel.rs`, wired directly
//! to [`crate::composition::ledger`] and [`crate::relational::schema::FunctionalDependency`].
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use std::collections::BTreeMap;

use serde_json::{Map, Value};

use crate::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger, CODA_MUR_TRIGGER_ID,
};
use crate::contracts::CanonicalTerminal;
use crate::relational::schema::FunctionalDependency;
use crate::rop::Refusal;

use super::value::{str_list_repr, str_repr, str_tuple_repr, tuple_repr, val_eq, val_repr, val_str};

/// One carrier row.
pub type Row = Map<String, Value>;

/// The `collapsed_image` slot of a witness pair.
#[derive(Clone, Debug)]
pub enum CollapsedImage {
    None,
    Tuple(Vec<Value>),
    Marker(String),
}

impl PartialEq for CollapsedImage {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::None, Self::None) => true,
            (Self::Tuple(a), Self::Tuple(b)) => values_eq(a, b),
            (Self::Marker(a), Self::Marker(b)) => a == b,
            _ => false,
        }
    }
}

impl CollapsedImage {
    /// Python-like `str()` rendering.
    pub fn render_str(&self) -> String {
        match self {
            Self::None => "None".to_string(),
            Self::Tuple(items) => {
                tuple_repr(&items.iter().map(val_repr).collect::<Vec<_>>())
            }
            Self::Marker(s) => s.clone(),
        }
    }

    /// Python-like `repr()` rendering.
    pub fn render_repr(&self) -> String {
        match self {
            Self::Marker(s) => str_repr(s),
            other => other.render_str(),
        }
    }
}

/// Minimal two-element constructive witness for a distinction, collision, or violation.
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
    fn eq(&self, other: &Self) -> bool {
        self.left_id == other.left_id
            && self.right_id == other.right_id
            && self.witness_kind == other.witness_kind
            && self.feature == other.feature
            && val_eq(&self.left_value, &other.left_value)
            && val_eq(&self.right_value, &other.right_value)
            && self.collapsed_image == other.collapsed_image
    }
}

/// How the protected law is interpreted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawMode {
    /// Collisions under `collapse_fields` agree on `protected_law_fields`.
    FunctionalDependency,
    /// `CODA_MUR` projection keeping `protected_law_fields` injective.
    RepresentationTransport,
    /// Explicit fallback mode name (evaluated as functional dependency, refused by subsumption).
    Other(String),
}

impl LawMode {
    /// Canonical mode string.
    pub fn as_str(&self) -> &str {
        match self {
            Self::FunctionalDependency => "functional_dependency",
            Self::RepresentationTransport => "representation_transport",
            Self::Other(s) => s,
        }
    }
}

/// Declarative `(carrier, collapse map, protected law)` kernel specification.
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

fn owned_strings<S: AsRef<str>>(items: &[S]) -> Vec<String> {
    items.iter().map(|s| s.as_ref().to_string()).collect()
}

impl NFKernelSpec {
    /// Constructs a spec with default flags matching `ir_kernel.py`.
    pub fn new<S: AsRef<str>>(
        contract_id: &str,
        key_field: &str,
        distinction_fields: &[S],
        collapse_fields: &[S],
        protected_law_fields: &[S],
    ) -> Self {
        Self {
            contract_id: contract_id.to_string(),
            key_field: key_field.to_string(),
            distinction_fields: owned_strings(distinction_fields),
            collapse_fields: owned_strings(collapse_fields),
            protected_law_fields: owned_strings(protected_law_fields),
            law_mode: LawMode::FunctionalDependency,
            require_support_floor: true,
            require_loss_ledger_on_admissible_collision: false,
            require_irreflexivity_declaration: true,
            require_protected_law_declaration: true,
        }
    }
}

/// Deterministic receipt emitted by [`evaluate_nf_kernel`] and [`evaluate_nf_kernel_with`].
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

/// Concatenation with first-seen order and duplicates removed.
pub fn ordered_union(a: &[String], b: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for item in a.iter().chain(b) {
        if !out.contains(item) {
            out.push(item.clone());
        }
    }
    out
}

fn values_eq(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| val_eq(x, y))
}

fn get_val(row: &Row, key: &str) -> Value {
    row.get(key).cloned().unwrap_or(Value::Null)
}

fn row_id(row: &Row, key_field: &str, fallback_idx: usize) -> String {
    match row.get(key_field) {
        Some(v) if !v.is_null() => val_str(v),
        _ => format!("row_{fallback_idx}"),
    }
}

fn make_witness(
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

struct EvalOutcome {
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

fn build_receipt(spec: &NFKernelSpec, n: usize, o: EvalOutcome) -> KernelEvaluationReceipt {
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

struct BlockArgs {
    cut_ok: bool,
    distinctions: Vec<ConstructiveWitnessPair>,
    cx: ConstructiveWitnessPair,
    local: &'static str,
    canonical: &'static str,
    reason: String,
}

fn blocked(spec: &NFKernelSpec, n: usize, args: BlockArgs) -> KernelEvaluationReceipt {
    build_receipt(
        spec,
        n,
        EvalOutcome {
            admitted_cut_ok: args.cut_ok,
            distinction_witnesses: args.distinctions,
            admissible_collisions: Vec::new(),
            obstructed_collisions: vec![args.cx.clone()],
            minimal_counterexample: Some(args.cx),
            loss_ledger: None,
            local_terminal: args.local,
            canonical_terminal: args.canonical,
            ok: false,
            reason: args.reason,
        },
    )
}

/// Evaluates `spec` with no explicitly asserted pairs and irreflexivity declared.
pub fn evaluate_nf_kernel(spec: &NFKernelSpec, carrier_rows: &[Row]) -> KernelEvaluationReceipt {
    evaluate_nf_kernel_with(spec, carrier_rows, None, true)
}

/// Evaluates `spec` on a finite carrier, enforcing WDP Level 00 terms and
/// extracting a minimal two-row counterexample on violation.
pub fn evaluate_nf_kernel_with(
    spec: &NFKernelSpec,
    carrier_rows: &[Row],
    asserted_pairs: Option<&[(String, String)]>,
    irreflexivity_declared: bool,
) -> KernelEvaluationReceipt {
    let n = carrier_rows.len();
    let row_ids: Vec<String> = carrier_rows
        .iter()
        .enumerate()
        .map(|(i, r)| row_id(r, &spec.key_field, i))
        .collect();
    let lookup = |name: &str| -> Option<&Row> {
        row_ids
            .iter()
            .zip(carrier_rows)
            .rev()
            .find(|(rid, _)| rid.as_str() == name)
            .map(|(_, r)| r)
    };
    let empty = Row::new();
    let first_or = |fallback: &str| row_ids.first().cloned().unwrap_or_else(|| fallback.to_string());

    if spec.require_support_floor && n < 2 {
        let only = first_or("<empty_carrier>");
        let cx = make_witness(
            &only,
            &only,
            "subsingleton_carrier",
            &spec.key_field,
            Value::String(only.clone()),
            Value::Null,
            CollapsedImage::None,
        );
        return blocked(
            spec,
            n,
            BlockArgs {
                cut_ok: false,
                distinctions: Vec::new(),
                cx,
                local: "SubsingletonCollapseRefusal",
                canonical: "Refuse",
                reason: format!(
                    "Support floor failed: carrier has {n} element(s); kernel requires |X| >= 2."
                ),
            },
        );
    }

    if spec.require_irreflexivity_declaration && !irreflexivity_declared {
        let first = first_or("<undeclared>");
        let cx = make_witness(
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
            BlockArgs {
                cut_ok: false,
                distinctions: Vec::new(),
                cx,
                local: "RequireIrreflexivityDeclaration",
                canonical: "Refuse",
                reason: "Irreflexivity law must be declared before asserting distinctions."
                    .to_string(),
            },
        );
    }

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
            let cx = make_witness(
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
                BlockArgs {
                    cut_ok: false,
                    distinctions,
                    cx,
                    local: "IrreflexivityViolation",
                    canonical: "Reject",
                    reason: format!(
                        "Term '{left_id}' asserted distinct from itself; violates irreflexivity."
                    ),
                },
            );
        }
        let left_row = lookup(left_id).unwrap_or(&empty);
        let right_row = lookup(right_id).unwrap_or(&empty);
        let differing = spec
            .distinction_fields
            .iter()
            .find(|f| match (left_row.get(*f), right_row.get(*f)) {
                (Some(a), Some(b)) => !val_eq(a, b),
                _ => false,
            });
        let Some(feat) = differing else {
            if asserted_pairs.is_some() {
                let probe = spec.distinction_fields.first().unwrap_or(&spec.key_field);
                let cx = make_witness(
                    left_id,
                    right_id,
                    "ghost_distinction",
                    probe,
                    get_val(left_row, probe),
                    get_val(right_row, probe),
                    CollapsedImage::None,
                );
                return blocked(
                    spec,
                    n,
                    BlockArgs {
                        cut_ok: false,
                        distinctions,
                        cx,
                        local: "GhostDistinctionViolation",
                        canonical: "Reject",
                        reason: format!(
                            "Asserted distinction ({left_id}, {right_id}) has zero witnessing differences across {}.",
                            str_tuple_repr(&spec.distinction_fields)
                        ),
                    },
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
            distinctions.push(make_witness(
                left_id,
                right_id,
                "distinction",
                feat,
                get_val(left_row, feat),
                get_val(right_row, feat),
                CollapsedImage::None,
            ));
        }
    }

    if spec.require_protected_law_declaration && spec.protected_law_fields.is_empty() {
        let first = first_or("<unrelativized>");
        let cx = make_witness(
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
            BlockArgs {
                cut_ok: true,
                distinctions,
                cx,
                local: "RequireProtectedLawDeclaration",
                canonical: "Refuse",
                reason:
                    "OBNF requires an explicit protected_law_fields declaration to relativize collisions."
                        .to_string(),
            },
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
        let first = row_ids
            .first()
            .cloned()
            .unwrap_or_else(|| "<row_0>".to_string());
        let second = row_ids.get(1).cloned().unwrap_or_else(|| first.clone());
        let left_value = carrier_rows
            .first()
            .map(|r| get_val(r, bad_pf))
            .unwrap_or(Value::Null);
        let cx = make_witness(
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
            BlockArgs {
                cut_ok: true,
                distinctions,
                cx,
                local: "TransportViolation",
                canonical: "Reject",
                reason: format!(
                    "Protected field '{bad_pf}' was dropped from target projection {}.",
                    str_tuple_repr(&spec.collapse_fields)
                ),
            },
        );
    }

    let mut obstructed: Vec<ConstructiveWitnessPair> = Vec::new();
    let mut seen_sig: Vec<(Vec<Value>, usize)> = Vec::new();
    for (idx, (rid, row)) in row_ids.iter().zip(carrier_rows).enumerate() {
        for pf in prot {
            if row.get(pf).is_none_or(Value::is_null) {
                let cx = make_witness(
                    rid,
                    rid,
                    "obstructed_collision",
                    pf,
                    get_val(row, pf),
                    Value::Null,
                    CollapsedImage::Marker("<null_protected_field>".to_string()),
                );
                return blocked(
                    spec,
                    n,
                    BlockArgs {
                        cut_ok: true,
                        distinctions,
                        cx,
                        local: "TransportViolation",
                        canonical: "Reject",
                        reason: format!("Row '{rid}' is missing or has null protected field '{pf}'."),
                    },
                );
            }
        }
        let sig: Vec<Value> = prot.iter().map(|pf| get_val(row, pf)).collect();
        match seen_sig.iter().find(|(s, _)| values_eq(s, &sig)) {
            Some((_, prev_idx)) => {
                let prev_id = &row_ids[*prev_idx];
                if prev_id != rid {
                    let prev_row = &carrier_rows[*prev_idx];
                    let feat = prot.first().map(String::as_str).unwrap_or("");
                    obstructed.push(make_witness(
                        prev_id,
                        rid,
                        "obstructed_collision",
                        feat,
                        get_val(prev_row, feat),
                        get_val(row, feat),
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
        return build_receipt(
            spec,
            n,
            EvalOutcome {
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

    let mut erased: Vec<String> = spec
        .distinction_fields
        .iter()
        .filter(|f| !spec.collapse_fields.contains(f))
        .cloned()
        .collect();
    erased.sort();
    erased.dedup();
    let non_prot: Vec<&String> = spec
        .collapse_fields
        .iter()
        .filter(|f| !prot.contains(f))
        .collect();

    let mut admissible: Vec<ConstructiveWitnessPair> = Vec::new();
    if !non_prot.is_empty() {
        let mut seen_nk: Vec<(Vec<Value>, String)> = Vec::new();
        for (rid, row) in row_ids.iter().zip(carrier_rows) {
            let sig: Vec<Value> = non_prot.iter().map(|f| get_val(row, f)).collect();
            let pos = seen_nk.iter().position(|(s, _)| values_eq(s, &sig));
            match pos {
                Some(p) if seen_nk[p].1 != *rid => {
                    let feat = non_prot[0];
                    admissible.push(make_witness(
                        &seen_nk[p].1,
                        rid,
                        "admissible_collision",
                        feat,
                        get_val(row, feat),
                        get_val(row, feat),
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
            admissible.push(make_witness(
                &row_ids[0],
                &row_ids[1],
                "admissible_collision",
                first_erased,
                get_val(&carrier_rows[0], first_erased),
                get_val(&carrier_rows[1], first_erased),
                CollapsedImage::Marker("<erased_attribute_quotient>".to_string()),
            ));
        }
        if spec.require_loss_ledger_on_admissible_collision {
            return match build_sealed_loss_ledger(
                &erased,
                carrier_rows,
                &spec.key_field,
                CODA_MUR_TRIGGER_ID,
            ) {
                Ok(ledger) => {
                    let ok_seal = verify_loss_ledger_integrity(&ledger).is_ok();
                    build_receipt(
                        spec,
                        n,
                        EvalOutcome {
                            admitted_cut_ok: true,
                            distinction_witnesses: distinctions,
                            admissible_collisions: admissible,
                            obstructed_collisions: Vec::new(),
                            minimal_counterexample: None,
                            loss_ledger: Some(ledger),
                            local_terminal: if ok_seal {
                                "DegradedTransportWithLoss"
                            } else {
                                "TransportViolation"
                            },
                            canonical_terminal: if ok_seal { "Quarantine" } else { "Reject" },
                            ok: ok_seal,
                            reason: format!(
                                "Lossy quotient projection recorded with sealed LossLedger over erased attributes {}.",
                                str_list_repr(&erased)
                            ),
                        },
                    )
                }
                Err(err) => build_receipt(
                    spec,
                    n,
                    EvalOutcome {
                        admitted_cut_ok: true,
                        distinction_witnesses: distinctions,
                        admissible_collisions: admissible,
                        obstructed_collisions: Vec::new(),
                        minimal_counterexample: None,
                        loss_ledger: None,
                        local_terminal: "TransportViolation",
                        canonical_terminal: "Reject",
                        ok: false,
                        reason: format!("Failed to seal LossLedger: {err}"),
                    },
                ),
            };
        }
    }

    build_receipt(
        spec,
        n,
        EvalOutcome {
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
            reason:
                "Projection preserves all protected determinants with zero unsealed attribute loss."
                    .to_string(),
        },
    )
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
                let cx = make_witness(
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
                    BlockArgs {
                        cut_ok: true,
                        distinctions,
                        cx,
                        local: "PromoteToObstruction",
                        canonical: "Reject",
                        reason: format!(
                            "Row '{rid}' has a missing or null attribute '{col}' required by kernel law."
                        ),
                    },
                );
            }
        }
    }

    let image = |r: &Row| -> Vec<Value> {
        spec.collapse_fields.iter().map(|c| get_val(r, c)).collect()
    };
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
            let violating = spec
                .protected_law_fields
                .iter()
                .find(|pf| !val_eq(&get_val(r_i, pf), &get_val(r_j, pf)));
            if let Some(pf) = violating {
                obstructed.push(make_witness(
                    &row_ids[i],
                    &row_ids[j],
                    "obstructed_collision",
                    pf,
                    get_val(r_i, pf),
                    get_val(r_j, pf),
                    CollapsedImage::Tuple(img_i.clone()),
                ));
            } else {
                let diff = spec
                    .distinction_fields
                    .iter()
                    .find(|df| !val_eq(&get_val(r_i, df), &get_val(r_j, df)))
                    .or(spec.distinction_fields.first())
                    .unwrap_or(&spec.key_field);
                admissible.push(make_witness(
                    &row_ids[i],
                    &row_ids[j],
                    "admissible_collision",
                    diff,
                    get_val(r_i, diff),
                    get_val(r_j, diff),
                    CollapsedImage::Tuple(img_i.clone()),
                ));
            }
        }
    }

    if let Some(cx) = obstructed.first().cloned() {
        let reason = format!(
            "Collision on {}={} between '{}' and '{}' violates protected field '{}': {} != {}.",
            str_tuple_repr(&spec.collapse_fields),
            cx.collapsed_image.render_str(),
            cx.left_id,
            cx.right_id,
            cx.feature,
            val_repr(&cx.left_value),
            val_repr(&cx.right_value)
        );
        return build_receipt(
            spec,
            n,
            EvalOutcome {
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

    let local = if admissible.is_empty() {
        "AdmittedCut"
    } else {
        "AcceptAdmissibleCollision"
    };
    build_receipt(
        spec,
        n,
        EvalOutcome {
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

/// Lowers a [`FunctionalDependency`] `X -> Y` into an [`NFKernelSpec`].
pub fn lower_fd_to_kernel_spec<S: AsRef<str>>(
    fd: &FunctionalDependency,
    key_field: &str,
    heading: &[S],
    contract_id: &str,
    require_support_floor: bool,
) -> NFKernelSpec {
    let det: Vec<String> = fd.determinant.iter().cloned().collect();
    let dep: Vec<String> = fd.dependent.iter().cloned().collect();
    let mut spec = NFKernelSpec::new(
        contract_id,
        key_field,
        &owned_strings(heading),
        &det,
        &dep,
    );
    spec.require_support_floor = require_support_floor;
    spec
}

/// Evaluates a slice of functional dependencies through lowered kernel specs,
/// returning the first rejecting receipt or the last admitted one.
pub fn evaluate_fds_via_kernel<S: AsRef<str>>(
    rows: &[Row],
    dependencies: &[FunctionalDependency],
    key_field: &str,
    heading: &[S],
    contract_id: &str,
) -> KernelEvaluationReceipt {
    let Some((first_fd, rest_fds)) = dependencies.split_first() else {
        let heading_owned = owned_strings(heading);
        let mut spec = NFKernelSpec::new(
            contract_id,
            key_field,
            &heading_owned,
            &[key_field.to_string()],
            &heading_owned,
        );
        spec.require_support_floor = false;
        return evaluate_nf_kernel(&spec, rows);
    };
    let mut last = evaluate_nf_kernel(
        &lower_fd_to_kernel_spec(first_fd, key_field, heading, contract_id, false),
        rows,
    );
    if !last.admitted {
        return last;
    }
    for fd in rest_fds {
        let r = evaluate_nf_kernel(
            &lower_fd_to_kernel_spec(fd, key_field, heading, contract_id, false),
            rows,
        );
        if !r.admitted {
            return r;
        }
        last = r;
    }
    last
}

/// Lowers a `CODA_MUR` representation projection into an [`NFKernelSpec`],
/// requiring a sealed [`LossLedger`] exactly when some source field is erased.
pub fn lower_coda_mur_to_kernel_spec<S: AsRef<str>>(
    source_fields: &[S],
    target_fields: &[S],
    key_field: &str,
    protected_fields: &[S],
    contract_id: &str,
    require_support_floor: bool,
) -> NFKernelSpec {
    let src = owned_strings(source_fields);
    let tgt = owned_strings(target_fields);
    let erased = src.iter().any(|f| !tgt.contains(f));
    let mut spec = NFKernelSpec::new(
        contract_id,
        key_field,
        &src,
        &tgt,
        &owned_strings(protected_fields),
    );
    spec.law_mode = LawMode::RepresentationTransport;
    spec.require_support_floor = require_support_floor;
    spec.require_loss_ledger_on_admissible_collision = erased;
    spec
}

/// Finite kernel-refinement decoder (`NF-16`): given a coarse projection `p` and
/// a finer projection `q` over an explicitly listed finite carrier, returns the
/// decoder from `q`-values to `p`-values when `q` refines `p` on every listed
/// element; otherwise refuses.
pub fn decode_from_finite(
    carrier: &[String],
    p: &BTreeMap<String, String>,
    q: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>, Refusal> {
    let mut decoder: BTreeMap<String, String> = BTreeMap::new();
    for x in carrier {
        let (Some(pv), Some(qv)) = (p.get(x), q.get(x)) else {
            return Err(Refusal::simple(
                "DECODE_INCOMPLETE",
                "projection missing for a carrier element",
                CanonicalTerminal::Refuse,
            ));
        };
        match decoder.get(qv) {
            Some(existing) if existing != pv => {
                return Err(Refusal::simple(
                    "DECODE_NOT_REFINEMENT",
                    "finer projection does not refine the coarser one",
                    CanonicalTerminal::Refuse,
                ));
            }
            _ => {
                decoder.insert(qv.clone(), pv.clone());
            }
        }
    }
    Ok(decoder)
}

/// Backwards-compatible column-index FD kernel specification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelSpec {
    pub fds: Vec<(Vec<usize>, usize)>,
}

/// Backwards-compatible witness scan over string-slice rows.
pub fn evaluate_kernel(spec: &KernelSpec, rows: &[Vec<String>]) -> Vec<(usize, usize, usize)> {
    let mut witnesses = Vec::new();
    for (fd_idx, (det, dep)) in spec.fds.iter().enumerate() {
        for i in 0..rows.len() {
            for j in (i + 1)..rows.len() {
                if det.iter().all(|&c| rows[i].get(c) == rows[j].get(c))
                    && rows[i].get(*dep) != rows[j].get(*dep)
                {
                    witnesses.push((fd_idx, i, j));
                }
            }
        }
    }
    witnesses
}
