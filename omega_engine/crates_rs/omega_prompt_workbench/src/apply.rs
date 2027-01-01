//! Apply healthy operations to a COPY of the seed.
//!
//! The edit rule is deliberately small and visible: for each witnessed slot of
//! a requested healthy operation, the catalogue's proposal text is inserted as
//! a bracketed note on a new line right after the witnessed clause (or at the
//! end of the seed for a whole-seed slot). Nothing is deleted and no original
//! byte moves relative to its neighbours, so the original wording stays in the
//! copy. The original seed is never altered; the copy has its own digest, a
//! diff list, and a lineage node. A lower residual afterwards is not a better
//! prompt, and a note can add obligations; both are shown. AuthorityEffect: None.

use crate::extract::Span;
use crate::ops::HealthyRef;
use crate::refuse;
use crate::util::sha256_hex;
use omega_symbol_game_runtime::refusal::Refusal;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diff {
    pub op: String,
    pub kind: String,
    /// Where in the ORIGINAL seed the text was inserted (a byte offset).
    pub at_original_byte: usize,
    /// The clause id the note follows, or "whole seed".
    pub anchor: String,
    pub inserted: String,
    /// Where the inserted text sits in the EDITED seed.
    pub edited_span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Applied {
    pub text: String,
    pub sha256: String,
    pub bytes: usize,
    pub diffs: Vec<Diff>,
    pub applied_ops: Vec<String>,
    pub rule: String,
}

pub const EDIT_RULE: &str = "insert_after_witnessed_clause: the catalogue proposal is added as a bracketed note on a new line after the witnessed clause; no original text is removed";

fn invalid(message: impl Into<String>) -> Refusal {
    refuse("OPERADS_INVALID", message)
}

fn clause_end(operads: &Value, seed: &str, clause: &str) -> Result<usize, Refusal> {
    let leaves = operads["tree"]["leaves"]
        .as_array()
        .ok_or_else(|| invalid("operads.tree.leaves is missing"))?;
    let leaf = leaves
        .iter()
        .find(|l| l["id"] == clause)
        .ok_or_else(|| invalid(format!("clause {clause} is not in operads.tree.leaves")))?;
    let (start, end) = (
        leaf["start_byte"].as_u64().map(|v| v as usize),
        leaf["end_byte"].as_u64().map(|v| v as usize),
    );
    let (Some(start), Some(end)) = (start, end) else {
        return Err(invalid(format!("clause {clause} has no byte span")));
    };
    let ok = start <= end
        && end <= seed.len()
        && seed.is_char_boundary(start)
        && seed.is_char_boundary(end)
        && leaf["text"].as_str() == Some(&seed[start..end]);
    if !ok {
        return Err(invalid(format!(
            "clause {clause} does not match the seed bytes it claims to cover"
        )));
    }
    Ok(end)
}

/// Apply `op_ids` (healthy-operation ids) to a copy of `seed`.
pub fn apply_healthy(
    seed: &str,
    operads: &Value,
    op_ids: &[String],
    known: &[HealthyRef],
) -> Result<Applied, Refusal> {
    struct Insertion {
        at: usize,
        order: usize,
        op: String,
        anchor: String,
        text: String,
    }
    let operations = operads["operations"]
        .as_array()
        .ok_or_else(|| invalid("operads.operations is missing"))?;
    let mut insertions: Vec<Insertion> = Vec::new();
    let mut applied_ops: Vec<String> = Vec::new();
    for (order, id) in op_ids.iter().enumerate() {
        if applied_ops.contains(id) {
            continue;
        }
        let healthy = known.iter().find(|h| &h.id == id).ok_or_else(|| {
            refuse(
                "OP_UNKNOWN",
                format!("{id} is not a known healthy operation"),
            )
        })?;
        let slots: Vec<&Value> = operations.iter().filter(|o| o["healthy"] == *id).collect();
        if slots.is_empty() {
            return Err(refuse(
                "OP_NOT_APPLICABLE",
                format!(
                    "{id} ({}) pairs with no witnessed anti-pattern in this seed, so there is nothing to apply it to",
                    healthy.name
                ),
            ));
        }
        let mut anchors: Vec<String> = Vec::new();
        for slot in slots {
            if slot["graft"] != "TYPED" {
                return Err(refuse(
                    "OP_NOT_APPLICABLE",
                    format!("{id}: the operad kernel did not accept the graft at this slot"),
                ));
            }
            let at = slot["at"]
                .as_str()
                .ok_or_else(|| invalid("an operation has no slot"))?;
            if anchors.iter().any(|a| a == at) {
                continue;
            }
            anchors.push(at.to_owned());
            let position = if at == "whole seed" {
                seed.len()
            } else {
                clause_end(operads, seed, at)?
            };
            insertions.push(Insertion {
                at: position,
                order,
                op: id.clone(),
                anchor: at.to_owned(),
                text: format!(
                    "\n[Proposed edit {} {}: {}]",
                    healthy.id, healthy.name, healthy.proposal
                ),
            });
        }
        applied_ops.push(id.clone());
    }
    if insertions.is_empty() {
        return Err(refuse(
            "OP_NOT_APPLICABLE",
            "no healthy operation was requested",
        ));
    }
    insertions.sort_by_key(|i| (i.at, i.order));
    let mut text = String::with_capacity(seed.len() + 512);
    let mut diffs: Vec<Diff> = Vec::new();
    let mut cursor = 0;
    for ins in &insertions {
        text.push_str(&seed[cursor..ins.at]);
        let start = text.len();
        text.push_str(&ins.text);
        diffs.push(Diff {
            op: ins.op.clone(),
            kind: "insert".to_owned(),
            at_original_byte: ins.at,
            anchor: ins.anchor.clone(),
            inserted: ins.text.clone(),
            edited_span: Span {
                start_byte: start,
                end_byte: text.len(),
            },
        });
        cursor = ins.at;
    }
    text.push_str(&seed[cursor..]);
    Ok(Applied {
        sha256: sha256_hex(text.as_bytes()),
        bytes: text.len(),
        text,
        diffs,
        applied_ops,
        rule: EDIT_RULE.to_owned(),
    })
}

fn witness_ids(operads: &Value) -> Vec<String> {
    let mut ids: Vec<String> = operads["witnesses"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(|w| w["anti_pattern"].as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    ids.sort();
    ids.dedup();
    ids
}

/// The weighted word-check residual before and after an edit, and which
/// witnesses disappeared or newly appeared. Words, not meaning.
/// The miner's reported L1 residual weight, or `None` when it reported none.
/// A missing or non-integer value is "not reported", never 0 (GAP-02): a
/// fallback score must not let a broken prompt look clean.
pub fn reported_l1(operads: &Value) -> Option<i64> {
    operads["l1_residual"]["value"].as_i64()
}

pub fn residual_delta(before: &Value, after: &Value) -> Value {
    let (vb, va) = (reported_l1(before), reported_l1(after));
    let change = match (vb, va) {
        (Some(b), Some(a)) => a.checked_sub(b),
        _ => None,
    };
    let status = if change.is_some() { "measured" } else { "not_reported" };
    let (b, a) = (witness_ids(before), witness_ids(after));
    let cleared: Vec<&String> = b.iter().filter(|w| !a.contains(w)).collect();
    let introduced: Vec<&String> = a.iter().filter(|w| !b.contains(w)).collect();
    let remaining: Vec<&String> = b.iter().filter(|w| a.contains(w)).collect();
    json!({
        "status": status,
        "before": vb,
        "after": va,
        "change": change,
        "witnesses_before": b,
        "witnesses_after": a,
        "cleared": cleared,
        "still_present": remaining,
        "introduced": introduced,
        "reading": "These are the catalogue's word checks re-run on the edited copy. A lower number means those word checks find fewer witnesses; it does not mean the edited prompt is better, safer or closer to what you meant. Check the diff against your intent. Anything listed under 'introduced' is a new obligation the edit created.",
    })
}
