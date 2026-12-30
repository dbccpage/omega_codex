//! Narrow first-order anti-unification and structural condition indexing/transport.
//!
//! AuthorityEffect: None.
//!
//! Ports `omega_engine/alephir/aleph_ir/domain/generalize.py` and the pure core
//! of `omega_engine/alephir/aleph_ir/infrastructure/conditions.py`.
//!
//! A proposed template is a shared statement schema: not a proof generalization,
//! not an unconditional symmetric edge, and not claimed least general.
//! `reconstructs` checks syntactic tree equality under substitution only --
//! not typed elaboration or definitional equality.

use crate::domain::expr::canonical_json;
use crate::outcome::{EngineError, RefusalReason};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

const MAX_TREE_DEPTH: usize = 512;

pub const RELATION_KINDS: [&str; 11] = [
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
    "conditional equivalence",
    "specialization",
    "transport",
    "shared statement schema",
    "shared proof generator",
    "countermodel",
    "unresolved",
];

pub const UNCONDITIONAL_SYMMETRIC: [&str; 4] = [
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
];

pub fn relation_is_unconditional_symmetric(kind: &str) -> bool {
    UNCONDITIONAL_SYMMETRIC.contains(&kind)
}

fn is_first_order(tag: &str) -> bool {
    matches!(tag, "c" | "v" | "sort" | "nat" | "str")
}

fn is_outside_fragment(tag: &str) -> bool {
    matches!(tag, "fvar" | "mvar" | "invalid")
}

fn is_nonneg_int(val: &Value) -> bool {
    match val {
        Value::Number(n) => {
            let s = n.to_string();
            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
        }
        _ => false,
    }
}

fn nonneg_usize(val: &Value) -> Option<usize> {
    if !is_nonneg_int(val) {
        return None;
    }
    val.as_u64().and_then(|u| usize::try_from(u).ok())
}

fn tag_of(tree: &Value) -> Option<&str> {
    tree.as_array()
        .and_then(|arr| arr.first())
        .and_then(Value::as_str)
}

fn valid_name(name: &Value) -> bool {
    match name {
        Value::String(_) | Value::Null => true,
        Value::Array(arr) if arr.len() == 2 => {
            valid_name(&arr[0]) && (arr[1].is_string() || is_nonneg_int(&arr[1]))
        }
        _ => false,
    }
}

fn valid_level(level: &Value, depth: usize) -> bool {
    if depth > MAX_TREE_DEPTH {
        return false;
    }
    let Some(arr) = level.as_array() else {
        return false;
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return false;
    };
    match tag {
        "0" => arr.len() == 1,
        "s" => arr.len() == 2 && valid_level(&arr[1], depth + 1),
        "max" | "imax" => {
            arr.len() == 3 && valid_level(&arr[1], depth + 1) && valid_level(&arr[2], depth + 1)
        }
        "u" => arr.len() == 2 && is_nonneg_int(&arr[1]),
        _ => false,
    }
}

#[derive(Debug)]
enum WalkRefuse {
    Refuse { code: &'static str, detail: String },
    BudgetHit { allocated: usize },
    Error(EngineError),
}

impl From<EngineError> for WalkRefuse {
    fn from(err: EngineError) -> Self {
        Self::Error(err)
    }
}

fn malformed(detail: impl Into<String>) -> WalkRefuse {
    WalkRefuse::Refuse {
        code: "malformed-tree",
        detail: detail.into(),
    }
}

fn validate(tree: &Value, allow_holes: bool, depth: usize) -> Result<(), WalkRefuse> {
    if depth > MAX_TREE_DEPTH {
        return Err(malformed("tree is nested too deeply to check"));
    }
    let Some(arr) = tree.as_array() else {
        return Err(malformed(format!("not a tagged tree: {tree}")));
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return Err(malformed(format!("not a tagged tree: {tree}")));
    };
    if tag == "hole" {
        if !allow_holes {
            return Err(malformed("pre-existing hole marker in input tree"));
        }
        let valid_hole = arr.len() == 2 && arr[1].as_str().is_some_and(|s| !s.is_empty());
        if !valid_hole {
            return Err(malformed("hole needs exactly one non-empty name"));
        }
        return Ok(());
    }
    if is_outside_fragment(tag) {
        return Err(WalkRefuse::Refuse {
            code: "unsupported-fragment",
            detail: format!("tag {tag:?} is outside the fragment"),
        });
    }
    match tag {
        "v" => {
            if arr.len() != 2 || !is_nonneg_int(&arr[1]) {
                return Err(malformed("v needs one non-negative de Bruijn index"));
            }
        }
        "sort" => {
            if arr.len() != 2 || !valid_level(&arr[1], depth + 1) {
                return Err(malformed("sort needs one valid universe level"));
            }
        }
        "c" => {
            let levels_ok = arr.len() == 3
                && valid_name(&arr[1])
                && arr[2]
                    .as_array()
                    .is_some_and(|ls| ls.iter().all(|l| valid_level(l, depth + 1)));
            if !levels_ok {
                return Err(malformed("c needs a name and a list of universe levels"));
            }
        }
        "nat" => {
            if arr.len() != 2 || !is_nonneg_int(&arr[1]) {
                return Err(malformed("nat needs one non-negative integer"));
            }
        }
        "str" => {
            if arr.len() != 2 || !arr[1].is_string() {
                return Err(malformed("str needs one string"));
            }
        }
        "@" => {
            if arr.len() != 3 {
                return Err(malformed("@ needs a function and an argument"));
            }
            validate(&arr[1], allow_holes, depth + 1)?;
            validate(&arr[2], allow_holes, depth + 1)?;
        }
        "pi" | "lam" => {
            let kind_ok = arr.len() == 4 && nonneg_usize(&arr[1]).is_some_and(|k| k <= 3);
            if !kind_ok {
                return Err(malformed(format!(
                    "{tag} needs a binder kind in 0..3, domain, body"
                )));
            }
            validate(&arr[2], allow_holes, depth + 1)?;
            validate(&arr[3], allow_holes, depth + 1)?;
        }
        "let" => {
            if arr.len() != 5 || !arr[1].is_boolean() {
                return Err(malformed("let needs a nondep flag, domain, value, body"));
            }
            validate(&arr[2], allow_holes, depth + 1)?;
            validate(&arr[3], allow_holes, depth + 1)?;
            validate(&arr[4], allow_holes, depth + 1)?;
        }
        "proj" => {
            if arr.len() != 4 || !valid_name(&arr[1]) || !is_nonneg_int(&arr[2]) {
                return Err(malformed("proj needs a name, non-negative index, and term"));
            }
            validate(&arr[3], allow_holes, depth + 1)?;
        }
        _ => return Err(malformed(format!("unknown tag {tag:?}"))),
    }
    Ok(())
}

fn has_out_of_scope(tree: &Value, depth: usize, internal: usize) -> bool {
    let Some(arr) = tree.as_array() else {
        return false;
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return false;
    };
    match tag {
        "v" if arr.len() >= 2 => match nonneg_usize(&arr[1]) {
            Some(idx) => idx >= depth + internal,
            None => true,
        },
        "@" if arr.len() >= 3 => {
            has_out_of_scope(&arr[1], depth, internal) || has_out_of_scope(&arr[2], depth, internal)
        }
        "pi" | "lam" if arr.len() >= 4 => {
            has_out_of_scope(&arr[2], depth, internal)
                || has_out_of_scope(&arr[3], depth, internal + 1)
        }
        "let" if arr.len() >= 5 => {
            has_out_of_scope(&arr[2], depth, internal)
                || has_out_of_scope(&arr[3], depth, internal)
                || has_out_of_scope(&arr[4], depth, internal + 1)
        }
        "proj" if arr.len() >= 4 => has_out_of_scope(&arr[3], depth, internal),
        _ => false,
    }
}

fn free_var_refusal(tree: &Value, depth: usize, internal: usize) -> Option<&'static str> {
    let arr = tree.as_array()?;
    let tag = arr.first()?.as_str()?;
    match tag {
        "v" if arr.len() >= 2 => {
            let idx = nonneg_usize(&arr[1])?;
            if idx < internal {
                None
            } else if idx - internal < depth {
                Some("capture")
            } else {
                Some("out-of-scope")
            }
        }
        "@" if arr.len() >= 3 => free_var_refusal(&arr[1], depth, internal)
            .or_else(|| free_var_refusal(&arr[2], depth, internal)),
        "pi" | "lam" if arr.len() >= 4 => free_var_refusal(&arr[2], depth, internal)
            .or_else(|| free_var_refusal(&arr[3], depth, internal + 1)),
        "let" if arr.len() >= 5 => free_var_refusal(&arr[2], depth, internal)
            .or_else(|| free_var_refusal(&arr[3], depth, internal))
            .or_else(|| free_var_refusal(&arr[4], depth, internal + 1)),
        "proj" if arr.len() >= 4 => free_var_refusal(&arr[3], depth, internal),
        _ => None,
    }
}

fn is_binder(tree: &Value) -> bool {
    matches!(tag_of(tree), Some("pi" | "lam"))
}

fn variable_head(mut node: &Value) -> bool {
    if tag_of(node) != Some("@") {
        return false;
    }
    while let Some(arr) = node.as_array() {
        if arr.first().and_then(Value::as_str) == Some("@") && arr.len() >= 2 {
            node = &arr[1];
        } else {
            break;
        }
    }
    tag_of(node) == Some("v")
}

fn has_variable_head(tree: &Value) -> bool {
    if variable_head(tree) {
        return true;
    }
    let Some(arr) = tree.as_array() else {
        return false;
    };
    match arr.first().and_then(Value::as_str) {
        Some("@") if arr.len() >= 3 => has_variable_head(&arr[1]) || has_variable_head(&arr[2]),
        Some("pi" | "lam") if arr.len() >= 4 => {
            has_variable_head(&arr[2]) || has_variable_head(&arr[3])
        }
        Some("let") if arr.len() >= 5 => {
            has_variable_head(&arr[2]) || has_variable_head(&arr[3]) || has_variable_head(&arr[4])
        }
        Some("proj") if arr.len() >= 4 => has_variable_head(&arr[3]),
        _ => false,
    }
}

fn unsupported_reason(left: &Value, right: &Value) -> Option<&'static str> {
    if variable_head(left) || variable_head(right) {
        return Some("variable in head position");
    }
    let left_binder = is_binder(left);
    let right_binder = is_binder(right);
    if left_binder || right_binder {
        if tag_of(left) != tag_of(right) {
            return Some("incompatible binders");
        }
        let (Some(la), Some(ra)) = (left.as_array(), right.as_array()) else {
            return Some("incompatible binder telescope");
        };
        if la.len() != 4 || ra.len() != 4 || la[1] != ra[1] {
            return Some("incompatible binder telescope");
        }
    }
    None
}

/// Replace holes, returning a fresh tree. Only child positions are traversed.
pub fn substitute(template: &Value, theta: &BTreeMap<String, Value>) -> Result<Value, EngineError> {
    let Some(arr) = template.as_array() else {
        return Err(EngineError::new(
            "malformed-template",
            format!("malformed template: {template}"),
        ));
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return Err(EngineError::new(
            "malformed-template",
            format!("malformed template: {template}"),
        ));
    };
    if tag == "hole" {
        if arr.len() != 2 {
            return Err(EngineError::new("malformed-template", "malformed hole"));
        }
        let Some(name) = arr[1].as_str().filter(|s| !s.is_empty()) else {
            return Err(EngineError::new("malformed-template", "malformed hole"));
        };
        return theta
            .get(name)
            .cloned()
            .ok_or_else(|| EngineError::new("unknown-hole", format!("unknown hole {name}")));
    }
    let spec: Option<(usize, &[usize])> = match tag {
        "@" => Some((3, &[1, 2])),
        "pi" | "lam" => Some((4, &[2, 3])),
        "let" => Some((5, &[2, 3, 4])),
        "proj" => Some((4, &[3])),
        _ => None,
    };
    if let Some((arity, children)) = spec {
        if arr.len() != arity {
            return Err(EngineError::new(
                "malformed-template",
                format!("malformed {tag}: arity {}", arr.len()),
            ));
        }
        let mut out = arr.clone();
        for &idx in children {
            out[idx] = substitute(&arr[idx], theta)?;
        }
        return Ok(Value::Array(out));
    }
    if is_first_order(tag) {
        return Ok(template.clone());
    }
    Err(EngineError::new(
        "malformed-template",
        format!("unknown template tag {tag:?}"),
    ))
}

fn reconstructs(
    template: &Value,
    substitutions: &[BTreeMap<String, Value>],
    originals: &[Value],
) -> bool {
    if substitutions.len() != originals.len() || originals.is_empty() {
        return false;
    }
    for (theta, original) in substitutions.iter().zip(originals.iter()) {
        match substitute(template, theta) {
            Ok(rebuilt) if &rebuilt == original => {}
            _ => return false,
        }
    }
    true
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct HoleInfo {
    pub name: String,
    #[serde(rename = "type")]
    pub hole_type: Option<Value>,
    pub type_obligation: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct AntiUnifyResult {
    pub status: String,
    pub refusal: Option<String>,
    pub detail: String,
    pub template: Option<Value>,
    pub substitutions: Option<Vec<BTreeMap<String, Value>>>,
    pub holes: Vec<HoleInfo>,
    pub relation: String,
    pub proof_generalization: bool,
    pub unconditional_symmetric: bool,
    pub reconstructs: bool,
    pub discovered: bool,
    pub certified: bool,
    pub type_obligations_certified: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AntiUnifyOutcome {
    Complete(AntiUnifyResult),
    BudgetExhausted { holes_allocated: usize },
}

fn refused_result(code: &str, detail: impl Into<String>, discovered: bool) -> AntiUnifyResult {
    AntiUnifyResult {
        status: "refused".to_owned(),
        refusal: Some(code.to_owned()),
        detail: detail.into(),
        template: None,
        substitutions: None,
        holes: Vec::new(),
        relation: "shared statement schema".to_owned(),
        proof_generalization: false,
        unconditional_symmetric: false,
        reconstructs: false,
        discovered,
        certified: false,
        type_obligations_certified: false,
    }
}

struct WalkState {
    holes: Vec<HoleInfo>,
    theta_left: BTreeMap<String, Value>,
    theta_right: BTreeMap<String, Value>,
    reuse: HashMap<String, String>,
    left_to_right: HashMap<String, String>,
    right_to_left: HashMap<String, String>,
    bijective_holes: bool,
    max_holes: Option<usize>,
}

impl WalkState {
    fn allocate_hole(
        &mut self,
        left: &Value,
        right: &Value,
        depth: usize,
        context: &[Value],
    ) -> Result<Value, WalkRefuse> {
        for side in [left, right] {
            match free_var_refusal(side, depth, 0) {
                Some("capture") => {
                    return Err(WalkRefuse::Refuse {
                        code: "capture",
                        detail: "substitution captures a surrounding binder".to_owned(),
                    });
                }
                Some("out-of-scope") => {
                    return Err(WalkRefuse::Refuse {
                        code: "out-of-scope",
                        detail: "de Bruijn index escapes every surrounding binder".to_owned(),
                    });
                }
                _ => {}
            }
        }
        let left_key = canonical_json(left)?;
        let right_key = canonical_json(right)?;
        if self.bijective_holes {
            if let Some(prev) = self.left_to_right.get(&left_key) {
                if prev != &right_key {
                    return Err(WalkRefuse::Refuse {
                        code: "inconsistent-substitution",
                        detail: "one term would map to two images".to_owned(),
                    });
                }
            }
            if let Some(prev) = self.right_to_left.get(&right_key) {
                if prev != &left_key {
                    return Err(WalkRefuse::Refuse {
                        code: "inconsistent-substitution",
                        detail: "one term would map to two images".to_owned(),
                    });
                }
            }
            self.left_to_right
                .insert(left_key.clone(), right_key.clone());
            self.right_to_left.insert(right_key, left_key);
        }

        let pair_key = canonical_json(&json!([context, left, right]))?;
        if let Some(existing) = self.reuse.get(&pair_key) {
            return Ok(json!(["hole", existing]));
        }
        if let Some(limit) = self.max_holes {
            if self.holes.len() >= limit {
                return Err(WalkRefuse::BudgetHit {
                    allocated: self.holes.len(),
                });
            }
        }
        let name = format!("h{}", self.holes.len());
        self.reuse.insert(pair_key, name.clone());
        self.holes.push(HoleInfo {
            name: name.clone(),
            hole_type: None,
            type_obligation: "unresolved".to_owned(),
        });
        self.theta_left.insert(name.clone(), left.clone());
        self.theta_right.insert(name.clone(), right.clone());
        Ok(json!(["hole", name]))
    }

    fn walk(
        &mut self,
        left: &Value,
        right: &Value,
        depth: usize,
        context: &mut Vec<Value>,
    ) -> Result<Value, WalkRefuse> {
        if depth > MAX_TREE_DEPTH {
            return Err(malformed("tree is nested too deeply to check"));
        }
        if let Some(reason) = unsupported_reason(left, right) {
            return Err(WalkRefuse::Refuse {
                code: "unsupported-higher-order",
                detail: reason.to_owned(),
            });
        }
        if left == right {
            if has_variable_head(left) {
                return Err(WalkRefuse::Refuse {
                    code: "unsupported-higher-order",
                    detail: "variable in head position".to_owned(),
                });
            }
            if has_out_of_scope(left, depth, 0) {
                return Err(WalkRefuse::Refuse {
                    code: "out-of-scope",
                    detail: "de Bruijn index escapes every surrounding binder".to_owned(),
                });
            }
            return Ok(left.clone());
        }
        let left_tag = tag_of(left);
        let right_tag = tag_of(right);
        if left_tag == Some("@") && right_tag == Some("@") {
            let la = left
                .as_array()
                .ok_or_else(|| malformed("expected array for @"))?;
            let ra = right
                .as_array()
                .ok_or_else(|| malformed("expected array for @"))?;
            if la[1] != ra[1]
                && tag_of(&la[1]).is_some_and(is_first_order)
                && tag_of(&ra[1]).is_some_and(is_first_order)
            {
                return Err(WalkRefuse::Refuse {
                    code: "incompatible-types",
                    detail: "function positions differ".to_owned(),
                });
            }
            let f = self.walk(&la[1], &ra[1], depth, context)?;
            let a = self.walk(&la[2], &ra[2], depth, context)?;
            return Ok(json!(["@", f, a]));
        }
        if left_tag == right_tag && matches!(left_tag, Some("pi" | "lam")) {
            let tag = left_tag.unwrap_or("pi");
            let la = left
                .as_array()
                .ok_or_else(|| malformed("expected array for binder"))?;
            let ra = right
                .as_array()
                .ok_or_else(|| malformed("expected array for binder"))?;
            context.push(json!([format!("{tag}-dom"), la[1]]));
            let dom = self.walk(&la[2], &ra[2], depth, context);
            context.pop();
            let dom = dom?;
            context.push(json!([tag, la[1], la[2], ra[2]]));
            let body = self.walk(&la[3], &ra[3], depth + 1, context);
            context.pop();
            let body = body?;
            return Ok(json!([tag, la[1], dom, body]));
        }
        if left_tag == Some("let") && right_tag == Some("let") {
            let la = left
                .as_array()
                .ok_or_else(|| malformed("expected array for let"))?;
            let ra = right
                .as_array()
                .ok_or_else(|| malformed("expected array for let"))?;
            if la[1] != ra[1] {
                return Err(WalkRefuse::Refuse {
                    code: "unsupported-fragment",
                    detail: "incompatible let telescope".to_owned(),
                });
            }
            context.push(json!(["let-dom", la[1]]));
            let dom = self.walk(&la[2], &ra[2], depth, context);
            context.pop();
            let dom = dom?;

            context.push(json!(["let-val", la[1], la[2], ra[2]]));
            let val = self.walk(&la[3], &ra[3], depth, context);
            context.pop();
            let val = val?;

            context.push(json!(["let", la[1], la[2], ra[2], la[3], ra[3]]));
            let body = self.walk(&la[4], &ra[4], depth + 1, context);
            context.pop();
            let body = body?;

            return Ok(json!(["let", la[1], dom, val, body]));
        }
        if left_tag == Some("proj") && right_tag == Some("proj") {
            let la = left
                .as_array()
                .ok_or_else(|| malformed("expected array for proj"))?;
            let ra = right
                .as_array()
                .ok_or_else(|| malformed("expected array for proj"))?;
            if la[1] != ra[1] || la[2] != ra[2] {
                return Err(WalkRefuse::Refuse {
                    code: "unsupported-fragment",
                    detail: "incompatible projection".to_owned(),
                });
            }
            context.push(json!(["proj", la[1], la[2]]));
            let inner = self.walk(&la[3], &ra[3], depth, context);
            context.pop();
            let inner = inner?;
            return Ok(json!(["proj", la[1], la[2], inner]));
        }
        if !left_tag.is_some_and(is_first_order) || !right_tag.is_some_and(is_first_order) {
            return Err(WalkRefuse::Refuse {
                code: "unsupported-fragment",
                detail: format!(
                    "tag {:?}/{:?} is outside the fragment",
                    left_tag.unwrap_or(""),
                    right_tag.unwrap_or("")
                ),
            });
        }
        self.allocate_hole(left, right, depth, context)
    }
}

/// Bounded first-order anti-unification matching `generalize.py:anti_unify`.
pub fn anti_unify(
    left: &Value,
    right: &Value,
    bijective_holes: bool,
    max_holes: Option<usize>,
) -> Result<AntiUnifyOutcome, EngineError> {
    if let Err(stop) = validate(left, false, 0).and_then(|_| validate(right, false, 0)) {
        return match stop {
            WalkRefuse::Refuse { code, detail } => Ok(AntiUnifyOutcome::Complete(refused_result(
                code, detail, true,
            ))),
            WalkRefuse::BudgetHit { allocated } => Ok(AntiUnifyOutcome::BudgetExhausted {
                holes_allocated: allocated,
            }),
            WalkRefuse::Error(e) => Err(e),
        };
    }

    let mut state = WalkState {
        holes: Vec::new(),
        theta_left: BTreeMap::new(),
        theta_right: BTreeMap::new(),
        reuse: HashMap::new(),
        left_to_right: HashMap::new(),
        right_to_left: HashMap::new(),
        bijective_holes,
        max_holes,
    };
    let mut context = Vec::new();
    let template = match state.walk(left, right, 0, &mut context) {
        Ok(t) => t,
        Err(WalkRefuse::Refuse { code, detail }) => {
            return Ok(AntiUnifyOutcome::Complete(refused_result(
                code, detail, true,
            )));
        }
        Err(WalkRefuse::BudgetHit { allocated }) => {
            return Ok(AntiUnifyOutcome::BudgetExhausted {
                holes_allocated: allocated,
            });
        }
        Err(WalkRefuse::Error(e)) => return Err(e),
    };

    let substitutions = vec![state.theta_left, state.theta_right];
    if !reconstructs(&template, &substitutions, &[left.clone(), right.clone()]) {
        return Ok(AntiUnifyOutcome::Complete(refused_result(
            "reconstruction-failed",
            "substitution did not reconstruct the original expression",
            true,
        )));
    }
    Ok(AntiUnifyOutcome::Complete(AntiUnifyResult {
        status: "proposed".to_owned(),
        refusal: None,
        detail: String::new(),
        template: Some(template),
        substitutions: Some(substitutions),
        holes: state.holes,
        relation: "shared statement schema".to_owned(),
        proof_generalization: false,
        unconditional_symmetric: relation_is_unconditional_symmetric("shared statement schema"),
        reconstructs: true,
        discovered: true,
        certified: false,
        type_obligations_certified: false,
    }))
}

fn hole_occurrences(template: &Value, depth: usize, out: &mut Vec<(String, usize)>) {
    let Some(arr) = template.as_array() else {
        return;
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return;
    };
    match tag {
        "hole" if arr.len() >= 2 => {
            if let Some(name) = arr[1].as_str() {
                out.push((name.to_owned(), depth));
            }
        }
        "@" if arr.len() >= 3 => {
            hole_occurrences(&arr[1], depth, out);
            hole_occurrences(&arr[2], depth, out);
        }
        "pi" | "lam" if arr.len() >= 4 => {
            hole_occurrences(&arr[2], depth, out);
            hole_occurrences(&arr[3], depth + 1, out);
        }
        "let" if arr.len() >= 5 => {
            hole_occurrences(&arr[2], depth, out);
            hole_occurrences(&arr[3], depth, out);
            hole_occurrences(&arr[4], depth + 1, out);
        }
        "proj" if arr.len() >= 4 => {
            hole_occurrences(&arr[3], depth, out);
        }
        _ => {}
    }
}

/// Accept a caller-supplied generator only after checking closedness and exact reconstruction.
pub fn supplied_generator_control(
    template: &Value,
    substitutions: &[BTreeMap<String, Value>],
    originals: &[Value],
) -> AntiUnifyResult {
    let check = || -> Result<Vec<String>, WalkRefuse> {
        if originals.len() < 2 || substitutions.len() != originals.len() {
            return Err(malformed(
                "need one substitution per original, at least two",
            ));
        }
        validate(template, true, 0)?;
        if has_variable_head(template) {
            return Err(WalkRefuse::Refuse {
                code: "unsupported-higher-order",
                detail: "variable in head position".to_owned(),
            });
        }
        if has_out_of_scope(template, 0, 0) {
            return Err(WalkRefuse::Refuse {
                code: "out-of-scope",
                detail: "de Bruijn index escapes every surrounding binder".to_owned(),
            });
        }
        for orig in originals {
            validate(orig, false, 0)?;
            if has_variable_head(orig) {
                return Err(WalkRefuse::Refuse {
                    code: "unsupported-higher-order",
                    detail: "variable in head position".to_owned(),
                });
            }
            if has_out_of_scope(orig, 0, 0) {
                return Err(WalkRefuse::Refuse {
                    code: "out-of-scope",
                    detail: "de Bruijn index escapes every surrounding binder".to_owned(),
                });
            }
        }
        let mut occurrences = Vec::new();
        hole_occurrences(template, 0, &mut occurrences);
        let mut hole_names: Vec<String> = Vec::new();
        for (name, _) in &occurrences {
            if !hole_names.contains(name) {
                hole_names.push(name.clone());
            }
        }
        let expected_set: std::collections::BTreeSet<&str> =
            hole_names.iter().map(String::as_str).collect();
        for theta in substitutions {
            let actual_set: std::collections::BTreeSet<&str> =
                theta.keys().map(String::as_str).collect();
            if actual_set != expected_set {
                return Err(malformed(
                    "substitution must name exactly the template holes",
                ));
            }
            for val in theta.values() {
                validate(val, false, 0)?;
                if has_variable_head(val) {
                    return Err(WalkRefuse::Refuse {
                        code: "unsupported-higher-order",
                        detail: "variable in head position".to_owned(),
                    });
                }
            }
            for (name, depth) in &occurrences {
                if let Some(val) = theta.get(name) {
                    match free_var_refusal(val, *depth, 0) {
                        Some("capture") => {
                            return Err(WalkRefuse::Refuse {
                                code: "capture",
                                detail: "substitution captures a surrounding binder".to_owned(),
                            });
                        }
                        Some("out-of-scope") => {
                            return Err(WalkRefuse::Refuse {
                                code: "out-of-scope",
                                detail: "de Bruijn index escapes every surrounding binder"
                                    .to_owned(),
                            });
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(hole_names)
    };

    let hole_names = match check() {
        Ok(names) => names,
        Err(WalkRefuse::Refuse { code, detail }) => {
            return refused_result(code, detail, false);
        }
        Err(WalkRefuse::BudgetHit { .. }) => {
            return refused_result("budget-exhausted", "hole budget hit", false);
        }
        Err(WalkRefuse::Error(e)) => {
            return refused_result(&e.code, e.detail, false);
        }
    };

    if !reconstructs(template, substitutions, originals) {
        return refused_result(
            "reconstruction-failed",
            "supplied substitution did not reconstruct the original",
            false,
        );
    }

    AntiUnifyResult {
        status: "accepted".to_owned(),
        refusal: None,
        detail: String::new(),
        template: Some(template.clone()),
        substitutions: Some(substitutions.to_vec()),
        holes: hole_names
            .into_iter()
            .map(|name| HoleInfo {
                name,
                hole_type: None,
                type_obligation: "unresolved".to_owned(),
            })
            .collect(),
        relation: "shared statement schema".to_owned(),
        proof_generalization: false,
        unconditional_symmetric: relation_is_unconditional_symmetric("shared statement schema"),
        reconstructs: true,
        discovered: false,
        certified: false,
        type_obligations_certified: false,
    }
}

// ---------------------------------------------------------------------------
// Structural condition indexing & transport (`conditions.py` pure port)
// ---------------------------------------------------------------------------

pub fn peel_pi_binders(mut tree: &Value) -> (Vec<(Value, Value)>, &Value) {
    let mut binders = Vec::new();
    while let Some(arr) = tree.as_array() {
        if arr.len() == 4 && arr[0].as_str() == Some("pi") {
            binders.push((arr[1].clone(), arr[2].clone()));
            tree = &arr[3];
        } else {
            break;
        }
    }
    (binders, tree)
}

fn is_true_const(v: &Value) -> bool {
    v == &json!(["c", [null, "True"], []])
}

/// Replace de Bruijn references by their positions in a proposed telescope.
pub fn translate(t: &Value, names: &[Option<usize>]) -> Result<Value, RefusalReason> {
    let Some(arr) = t.as_array() else {
        return Err(RefusalReason::generalization_refused(
            "unsupported-condition",
            "nested binder or unsupported expression",
        ));
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return Err(RefusalReason::generalization_refused(
            "unsupported-condition",
            "nested binder or unsupported expression",
        ));
    };
    match tag {
        "v" if arr.len() >= 2 => {
            let Some(idx) = nonneg_usize(&arr[1]) else {
                return Err(RefusalReason::generalization_refused(
                    "unavailable-binder",
                    "unavailable binder",
                ));
            };
            if idx >= names.len() {
                return Err(RefusalReason::generalization_refused(
                    "unavailable-binder",
                    "unavailable binder",
                ));
            }
            let pos = names.len() - 1 - idx;
            let Some(mapped) = names[pos] else {
                return Err(RefusalReason::generalization_refused(
                    "unavailable-binder",
                    "unavailable binder",
                ));
            };
            Ok(json!(["ref", mapped]))
        }
        "@" if arr.len() >= 3 => {
            let lhs = translate(&arr[1], names)?;
            let rhs = translate(&arr[2], names)?;
            Ok(json!(["@", lhs, rhs]))
        }
        "c" | "sort" | "nat" | "str" => Ok(t.clone()),
        _ => Err(RefusalReason::generalization_refused(
            "unsupported-condition",
            "nested binder or unsupported expression",
        )),
    }
}

fn next_permutation(slice: &mut [usize]) -> bool {
    if slice.len() < 2 {
        return false;
    }
    let mut i = slice.len() - 2;
    while slice[i] >= slice[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = slice.len() - 1;
    while slice[j] <= slice[i] {
        j -= 1;
    }
    slice.swap(i, j);
    slice[i + 1..].reverse();
    true
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct CanonicalCondition {
    pub key: String,
    pub mapping: Vec<Option<usize>>,
}

/// Canonical `pi-unit/v1` condition key and binder index mapping (`conditions.py:canonical`).
pub fn canonical_condition(
    tree: &Value,
    universes: usize,
) -> Result<CanonicalCondition, RefusalReason> {
    // ALEPHIR_REFACTOR_003: validate the AST before canonicalizing, exactly
    // as `anti_unify` does; malformed nodes are refused, not keyed.
    match validate(tree, false, 0) {
        Ok(()) => {}
        Err(WalkRefuse::Refuse { code, detail }) => {
            return Err(RefusalReason::generalization_refused(code, detail));
        }
        Err(WalkRefuse::BudgetHit { allocated }) => {
            return Err(RefusalReason::generalization_refused(
                "budget",
                format!("validation budget hit after {allocated}"),
            ));
        }
        Err(WalkRefuse::Error(e)) => {
            return Err(RefusalReason::generalization_refused(&e.code, e.detail));
        }
    }
    let (binders, goal) = peel_pi_binders(tree);
    if binders.len() > 5 {
        return Err(RefusalReason::generalization_refused(
            "permutation-budget",
            "permutation budget",
        ));
    }
    let mut keep = Vec::new();
    for (i, (kind, domain)) in binders.iter().enumerate() {
        if nonneg_usize(kind) == Some(0) && is_true_const(domain) {
            let mut names: Vec<Option<usize>> = (0..binders.len()).map(Some).collect();
            names[i] = None;
            let mut droppable = true;
            for (j, (_, later)) in binders.iter().enumerate().skip(i + 1) {
                if translate(later, &names[..j]).is_err() {
                    droppable = false;
                    break;
                }
            }
            if droppable && translate(goal, &names).is_ok() {
                continue;
            }
        }
        keep.push(i);
    }

    let mut best: Option<CanonicalCondition> = None;
    let mut perm = keep.clone();
    loop {
        let mut names: Vec<Option<usize>> = vec![None; binders.len()];
        let mut domains: Vec<Value> = Vec::with_capacity(perm.len());
        let mut ok = true;
        for (pos, &i) in perm.iter().enumerate() {
            let (ref info, ref dom) = binders[i];
            match translate(dom, &names[..i]) {
                Ok(t_dom) => {
                    domains.push(json!([info, t_dom]));
                    names[i] = Some(pos);
                }
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            if let Ok(t_goal) = translate(goal, &names) {
                let key = canonical_json(&json!(["pi-unit/v1", universes, domains, t_goal]))
                    .map_err(|e| RefusalReason::generalization_refused(&e.code, e.detail))?;
                match &best {
                    None => {
                        best = Some(CanonicalCondition {
                            key,
                            mapping: names,
                        });
                    }
                    Some(prev) if key < prev.key => {
                        best = Some(CanonicalCondition {
                            key,
                            mapping: names,
                        });
                    }
                    _ => {}
                }
            }
        }
        if !next_permutation(&mut perm) {
            break;
        }
    }

    best.ok_or_else(|| {
        RefusalReason::generalization_refused(
            "no-well-scoped-permutation",
            "no supported well-scoped permutation",
        )
    })
}

/// Closed allowlist renderer matching `conditions.py:render`.
pub fn render_condition(tree: &Value, context: &[String]) -> Result<String, RefusalReason> {
    let outside = || {
        RefusalReason::generalization_refused(
            "outside-certificate-vocabulary",
            "outside certificate vocabulary",
        )
    };
    let arr = tree.as_array().ok_or_else(outside)?;
    let tag = arr.first().and_then(Value::as_str).ok_or_else(outside)?;
    match tag {
        "pi" if arr.len() == 4 && nonneg_usize(&arr[1]) == Some(0) => {
            let x = format!("_x{}", context.len());
            let dom = render_condition(&arr[2], context)?;
            let mut next_ctx = context.to_vec();
            next_ctx.push(x.clone());
            let body = render_condition(&arr[3], &next_ctx)?;
            Ok(format!("(∀ ({x} : {dom}), {body})"))
        }
        "v" if arr.len() == 2 => {
            let idx = nonneg_usize(&arr[1]).ok_or_else(outside)?;
            if idx >= context.len() {
                return Err(outside());
            }
            let pos = context.len() - 1 - idx;
            Ok(context[pos].clone())
        }
        "sort" if tree == &json!(["sort", ["0"]]) => Ok("Prop".to_owned()),
        "@" if arr.len() == 3 => {
            let f = render_condition(&arr[1], context)?;
            let a = render_condition(&arr[2], context)?;
            Ok(format!("({f} {a})"))
        }
        "c" if arr.len() == 3 => {
            let name_arr = arr[1].as_array().ok_or_else(outside)?;
            if name_arr.len() != 2 || !name_arr[0].is_null() {
                return Err(outside());
            }
            let cname = name_arr[1].as_str().ok_or_else(outside)?;
            let levels = arr[2].as_array().ok_or_else(outside)?;
            if matches!(
                cname,
                "Nat" | "Bool" | "True" | "False" | "And" | "Or" | "Iff"
            ) && levels.is_empty()
            {
                return Ok(format!("@{cname}"));
            }
            if cname == "Eq" {
                if arr[2] == json!([["0"]]) {
                    return Ok("@Eq.{0}".to_owned());
                }
                if arr[2] == json!([["s", ["0"]]]) {
                    return Ok("@Eq.{1}".to_owned());
                }
            }
            Err(outside())
        }
        _ => Err(outside()),
    }
}

pub fn transport_term(
    src: &[Option<usize>],
    dst: &[Option<usize>],
) -> Result<String, RefusalReason> {
    let xs: Vec<String> = (0..dst.len()).map(|i| format!("_x{i}")).collect();
    let mut args = Vec::with_capacity(src.len());
    for item in src {
        match item {
            None => args.push("True.intro".to_owned()),
            Some(v) => {
                let pos = dst
                    .iter()
                    .position(|d| d.as_ref() == Some(v))
                    .ok_or_else(|| {
                        RefusalReason::generalization_refused(
                            "structural-mismatch",
                            "binder mapping mismatch",
                        )
                    })?;
                args.push(xs[pos].clone());
            }
        }
    }
    let binders = if xs.is_empty() {
        "h".to_owned()
    } else {
        format!("h {}", xs.join(" "))
    };
    let applied = if args.is_empty() {
        "h".to_owned()
    } else {
        format!("h {}", args.join(" "))
    };
    Ok(format!("fun {binders} => {applied}"))
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct TransportCertificate {
    pub canonical_key: String,
    pub left_mapping: Vec<Option<usize>>,
    pub right_mapping: Vec<Option<usize>>,
    pub source: String,
}

/// Generate a Lean 4 transport theorem source when both sides share a `pi-unit/v1` canonical key.
pub fn transport_certificate(
    left: &Value,
    right: &Value,
) -> Result<TransportCertificate, RefusalReason> {
    transport_certificate_with_universes(left, right, 0)
}

/// `transport_certificate` for two statements over the same number of
/// universe parameters (ALEPHIR_REFACTOR_003). The canonical key is
/// computed with the true `universes`, so it equals the `pi-unit/v1` key the
/// condition index stores for these declarations; the former code always
/// used 0 here while the index used the real count.
pub fn transport_certificate_with_universes(
    left: &Value,
    right: &Value,
    universes: usize,
) -> Result<TransportCertificate, RefusalReason> {
    let a = canonical_condition(left, universes)?;
    let b = canonical_condition(right, universes)?;
    if a.key != b.key {
        return Err(RefusalReason::generalization_refused(
            "structural-mismatch",
            "structural mismatch",
        ));
    }
    let left_rendered = render_condition(left, &[])?;
    let right_rendered = render_condition(right, &[])?;
    let fwd = transport_term(&a.mapping, &b.mapping)?;
    let bwd = transport_term(&b.mapping, &a.mapping)?;
    let source = format!(
        "theorem transported : {left_rendered} ↔ {right_rendered} :=\n  ⟨{fwd}, {bwd}⟩\n#print axioms transported\n"
    );
    Ok(TransportCertificate {
        canonical_key: a.key,
        left_mapping: a.mapping,
        right_mapping: b.mapping,
        source,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(name: &str) -> Value {
        json!(["c", [null, name], []])
    }

    fn app(f: Value, a: Value) -> Value {
        json!(["@", f, a])
    }

    fn pi(dom: Value, body: Value, kind: u64) -> Value {
        json!(["pi", kind, dom, body])
    }

    fn lam(dom: Value, body: Value, kind: u64) -> Value {
        json!(["lam", kind, dom, body])
    }

    fn let_expr(dom: Value, val: Value, body: Value, nondep: bool) -> Value {
        json!(["let", nondep, dom, val, body])
    }

    #[test]
    fn context_keyed_hole_reuse_and_bijective_guard() {
        let nat = c("Nat");
        let left = app(app(c("f"), c("a")), lam(nat.clone(), c("a"), 0));
        let right = app(app(c("f"), c("b")), lam(nat.clone(), c("b"), 0));
        let AntiUnifyOutcome::Complete(res) = anti_unify(&left, &right, false, None).unwrap()
        else {
            panic!("expected complete outcome");
        };
        assert_eq!(res.status, "proposed");
        assert_eq!(res.holes.len(), 2);
        assert!(res.reconstructs);
        assert!(!res.certified);
        assert!(!res.proof_generalization);

        let left_dup = app(app(c("f"), c("a")), c("a"));
        let right_dup = app(app(c("f"), c("b")), c("c"));
        let AntiUnifyOutcome::Complete(bij_refused) =
            anti_unify(&left_dup, &right_dup, true, None).unwrap()
        else {
            panic!("expected refusal");
        };
        assert_eq!(bij_refused.status, "refused");
        assert_eq!(
            bij_refused.refusal.as_deref(),
            Some("inconsistent-substitution")
        );
    }

    #[test]
    fn let_capture_out_of_scope_and_max_holes_budget() {
        let nat = c("Nat");
        let left = let_expr(nat.clone(), c("a"), app(c("f"), json!(["v", 0])), false);
        let right = let_expr(nat.clone(), c("a"), app(c("f"), c("b")), false);
        let AntiUnifyOutcome::Complete(res) = anti_unify(&left, &right, false, None).unwrap()
        else {
            panic!("expected complete outcome");
        };
        assert_eq!(res.refusal.as_deref(), Some("capture"));

        let bool_v = lam(nat, json!(["v", true]), 0);
        let ok_v = lam(c("Nat"), json!(["v", 1]), 0);
        let AntiUnifyOutcome::Complete(res_bool) = anti_unify(&bool_v, &ok_v, false, None).unwrap()
        else {
            panic!("expected complete outcome");
        };
        assert_eq!(res_bool.refusal.as_deref(), Some("malformed-tree"));

        let b_left = app(app(c("f"), c("a")), c("c"));
        let b_right = app(app(c("f"), c("b")), c("d"));
        let budget = anti_unify(&b_left, &b_right, false, Some(1)).unwrap();
        assert!(matches!(
            budget,
            AntiUnifyOutcome::BudgetExhausted { holes_allocated: 1 }
        ));
    }

    #[test]
    fn canonical_condition_permutes_independent_binders_and_drops_extra_true() {
        let nat = c("Nat");
        let bool_ty = c("Bool");
        let eq0 = json!(["c", [null, "Eq"], [["0"]]]);
        // ∀ (n : Nat) (b : Bool), Eq b b  vs  ∀ (b : Bool) (t : True) (n : Nat), Eq b b
        let left = pi(
            nat.clone(),
            pi(
                bool_ty.clone(),
                app(
                    app(app(eq0.clone(), bool_ty.clone()), json!(["v", 0])),
                    json!(["v", 0]),
                ),
                0,
            ),
            0,
        );
        let right = pi(
            bool_ty.clone(),
            pi(
                c("True"),
                pi(
                    nat,
                    app(app(app(eq0, bool_ty), json!(["v", 2])), json!(["v", 2])),
                    0,
                ),
                0,
            ),
            0,
        );
        let cert = transport_certificate(&left, &right).unwrap();
        assert!(cert.source.contains("theorem transported :"));
        assert!(cert.source.contains("True.intro"));
        assert!(cert.source.contains("#print axioms transported"));
    }
}
