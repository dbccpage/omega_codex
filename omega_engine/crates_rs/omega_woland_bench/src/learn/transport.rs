//! Host transport of a learned operand into another disguise. AuthorityEffect: None.
//!
//! A mined operand names its source disguise's relation words ("ferromagnetically",
//! "antiferromagnetically"). Another disguise says the same two relations with other
//! words. `relation_roles` is a declared, host-owned map: it rewrites each quoted
//! source word into the target word of the same role (same, flipped) and rebuilds
//! the cue from the roles the source cue named. It is extra structure the bench
//! supplies, not something the model learned: a T6 score under it measures whether a
//! role-translated operand helps, and the report says when an operand was transported.
//! Nothing is admitted here; a transported operand inherits its parent's admission.
use super::mine::cue_pattern;
use crate::arms::OperandText;
use crate::disguise::Disguise;
use crate::manifest::sha256_hex;

pub const RELATION_ROLES: &str = "relation_roles";

fn quoted(w: &str) -> String {
    format!("\"{w}\"")
}

/// The operand rewritten for `to`, or `None` when no checked transport exists:
/// either disguise has no relation words (a Condorcet control), the operand does
/// not quote its source words, or a source word survives the rewrite.
pub fn transport(op: &OperandText, from: Disguise, to: Disguise) -> Option<OperandText> {
    if from == to {
        return Some(op.clone());
    }
    let (src_same, src_flip) = from.relation_words()?;
    let (dst_same, dst_flip) = to.relation_words()?;
    let cue_line = op.text.lines().find(|l| l.starts_with("Recognition cue:"))?;
    // The flipped word may contain the same word ("antiferromagnetically"), so
    // match quoted forms and replace the flipped one first through placeholders.
    let mut roles = Vec::new();
    if cue_line.contains(&quoted(src_same)) {
        roles.push(dst_same);
    }
    if cue_line.contains(&quoted(src_flip)) {
        roles.push(dst_flip);
    }
    if roles.is_empty() {
        return None;
    }
    let text = op
        .text
        .replace(&quoted(src_flip), "\u{0}F\u{0}")
        .replace(&quoted(src_same), "\u{0}S\u{0}")
        .replace("\u{0}F\u{0}", &quoted(dst_flip))
        .replace("\u{0}S\u{0}", &quoted(dst_same));
    let leftover = regex::Regex::new(&cue_pattern(&[src_same, src_flip])).ok()?;
    if leftover.is_match(&text) {
        return None;
    }
    Some(OperandText { id: format!("op-{}", &sha256_hex(text.as_bytes())[..16]), text, cue_pattern: cue_pattern(&roles) })
}
