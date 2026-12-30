//! Candidate-pair, rare-subterm, and law-shape detection (`detect_*.py` port).
//!
//! AuthorityEffect: None. Every hit and candidate pair is a syntactic lead only,
//! never a proved equivalence.

use crate::domain::expr::{canonical_json, sha256_hex};
use crate::outcome::EngineError;
use serde::{Deserialize, Serialize, Serializer};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub const CONFIDENCE: &str = "syntactic-lead";

pub const LAWS: [&str; 8] = [
    "classification",
    "representative",
    "idempotence",
    "readout_preservation",
    "reconstruction",
    "transformation_descent",
    "binary_transport",
    "certificate_validation",
];

fn pilot_role_for(law: &str) -> Option<&'static str> {
    match law {
        "classification" => Some("classifier"),
        "reconstruction" => Some("round_trip"),
        "readout_preservation" => Some("readout_invariance"),
        "idempotence" => Some("idempotence"),
        "binary_transport" => Some("binary_transport"),
        _ => None,
    }
}

fn is_logical_head(head: &str) -> bool {
    matches!(head, "Eq" | "Iff" | "And" | "Or" | "Not" | "Exists" | "HEq")
}

fn is_accept_leaf(leaf: &str) -> bool {
    matches!(
        leaf,
        "accept"
            | "accepted"
            | "accepts"
            | "validate"
            | "validates"
            | "valid"
            | "isValid"
            | "is_valid"
            | "check"
            | "checks"
            | "verify"
            | "verifies"
            | "certified"
            | "admit"
            | "admits"
    )
}

fn is_true_leaf(leaf: &str) -> bool {
    matches!(leaf, "true" | "True")
}

fn is_match_helper(name: &str) -> bool {
    name.split('.').any(|seg| {
        seg.strip_prefix("match_")
            .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
    })
}

/// Exact reduced rational matching Python `fractions.Fraction`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExactRational {
    num: i128,
    den: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl ExactRational {
    pub fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    pub fn new(num: i128, den: i128) -> Result<Self, EngineError> {
        if den == 0 {
            return Err(EngineError::new(
                "division-by-zero",
                "rational denominator is zero",
            ));
        }
        if num == 0 {
            return Ok(Self::zero());
        }
        let sign = if (num < 0) ^ (den < 0) { -1i128 } else { 1i128 };
        let abs_n = num.unsigned_abs();
        let abs_d = den.unsigned_abs();
        let g = gcd_u128(abs_n, abs_d);
        let rn = i128::try_from(abs_n / g)
            .map_err(|_| EngineError::new("arithmetic-overflow", "rational numerator overflow"))?;
        let rd = i128::try_from(abs_d / g).map_err(|_| {
            EngineError::new("arithmetic-overflow", "rational denominator overflow")
        })?;
        Ok(Self {
            num: sign * rn,
            den: rd,
        })
    }

    pub fn checked_add(self, other: Self) -> Result<Self, EngineError> {
        if self.num == 0 {
            return Ok(other);
        }
        if other.num == 0 {
            return Ok(self);
        }
        let g = gcd_u128(self.den.unsigned_abs(), other.den.unsigned_abs()) as i128;
        let left_scale = other.den / g;
        let right_scale = self.den / g;
        let lhs = self
            .num
            .checked_mul(left_scale)
            .ok_or_else(|| EngineError::new("arithmetic-overflow", "rational add overflow"))?;
        let rhs = other
            .num
            .checked_mul(right_scale)
            .ok_or_else(|| EngineError::new("arithmetic-overflow", "rational add overflow"))?;
        let num = lhs
            .checked_add(rhs)
            .ok_or_else(|| EngineError::new("arithmetic-overflow", "rational add overflow"))?;
        let den = self
            .den
            .checked_mul(left_scale)
            .ok_or_else(|| EngineError::new("arithmetic-overflow", "rational den overflow"))?;
        Self::new(num, den)
    }
}

impl std::fmt::Display for ExactRational {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// Full 256-bit product of two `u128` values as `(high, low)` limbs.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    const MASK: u128 = (1u128 << 64) - 1;
    let (a_hi, a_lo) = (a >> 64, a & MASK);
    let (b_hi, b_lo) = (b >> 64, b & MASK);
    let ll = a_lo * b_lo;
    let lh = a_lo * b_hi;
    let hl = a_hi * b_lo;
    let hh = a_hi * b_hi;
    let mid = (ll >> 64) + (lh & MASK) + (hl & MASK);
    let low = (ll & MASK) | (mid << 64);
    let high = hh + (lh >> 64) + (hl >> 64) + (mid >> 64);
    (high, low)
}

impl Ord for ExactRational {
    /// Exact order for every reduced `i128` rational (`den > 0`): sign first,
    /// then a 256-bit cross product of the magnitudes. No float fallback.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let sign_a = self.num.signum();
        let sign_b = other.num.signum();
        if sign_a != sign_b {
            return sign_a.cmp(&sign_b);
        }
        if sign_a == 0 {
            return Ordering::Equal;
        }
        let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
        let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
        let magnitude = lhs.cmp(&rhs);
        if sign_a > 0 {
            magnitude
        } else {
            magnitude.reverse()
        }
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Serialize for ExactRational {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.to_string())
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DetectRecord {
    pub file: String,
    pub name: String,
    pub kind: String,
    pub universe_count: i64,
    pub type_tree: Value,
    pub body: Option<Value>,
    pub group: Option<String>,
    pub module: String,
}

impl DetectRecord {
    pub fn from_json_value(val: &Value) -> Result<Self, EngineError> {
        if let Some(arr) = val.as_array() {
            if arr.len() != 6 {
                return Err(EngineError::new(
                    "malformed-record",
                    format!("pilot row expected 6 items, got {}", arr.len()),
                ));
            }
            let file = value_to_str_lossy(&arr[0]);
            let name = value_to_str_lossy(&arr[1]);
            let kind = value_to_str_lossy(&arr[2]);
            let uc = arr[3].as_i64().ok_or_else(|| {
                EngineError::new("malformed-record", "pilot row universe_count must be int")
            })?;
            let type_tree = arr[4].clone();
            let body = if arr[5].is_null() {
                None
            } else {
                Some(arr[5].clone())
            };
            return Ok(Self {
                file,
                name,
                kind,
                universe_count: uc,
                type_tree,
                body,
                group: None,
                module: String::new(),
            });
        }
        let obj = val.as_object().ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                "detection record must be object or 6-array",
            )
        })?;
        let name = obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| EngineError::new("malformed-record", "record missing string 'name'"))?
            .to_owned();
        let kind = obj
            .get("kind")
            .and_then(Value::as_str)
            .ok_or_else(|| EngineError::new("malformed-record", "record missing string 'kind'"))?
            .to_owned();
        if obj.contains_key("type_tree") || obj.contains_key("body_tree") {
            let extra = obj.get("extra").and_then(Value::as_object);
            let group = extra
                .and_then(|e| e.get("group"))
                .and_then(Value::as_str)
                .map(str::to_owned);
            let lp_len = obj
                .get("level_params")
                .and_then(Value::as_array)
                .map(|a| a.len() as i64)
                .unwrap_or(0);
            let universe_count = obj
                .get("universe_count")
                .and_then(Value::as_i64)
                .unwrap_or(lp_len);
            let type_tree = obj.get("type_tree").cloned().unwrap_or(Value::Null);
            let body = obj.get("body_tree").filter(|v| !v.is_null()).cloned();
            return Ok(Self {
                file: obj
                    .get("source_file")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned(),
                name,
                kind,
                universe_count,
                type_tree,
                body,
                group,
                module: obj
                    .get("module")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_owned(),
            });
        }
        let type_tree = obj
            .get("type_tree")
            .or_else(|| obj.get("type"))
            .cloned()
            .unwrap_or(Value::Null);
        let body = obj.get("body").filter(|v| !v.is_null()).cloned();
        let universe_count = obj
            .get("universe_count")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        Ok(Self {
            file: obj
                .get("file")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned(),
            name,
            kind,
            universe_count,
            type_tree,
            body,
            group: obj.get("group").and_then(Value::as_str).map(str::to_owned),
            module: obj
                .get("module")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned(),
        })
    }
}

fn value_to_str_lossy(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Null => String::new(),
        other => other.to_string(),
    }
}

pub fn group_of(r: &DetectRecord) -> String {
    if let Some(ref g) = r.group {
        if !g.is_empty() {
            return g.clone();
        }
    }
    for text in [&r.file, &r.module] {
        for part in text.split(['/', '.']) {
            if part == "Aleph" || part == "Math" {
                return part.to_owned();
            }
        }
    }
    let src = if !r.file.is_empty() {
        r.file.as_str()
    } else {
        r.module.as_str()
    };
    src.split(['/', '.'])
        .find(|p| !p.is_empty())
        .unwrap_or("")
        .to_owned()
}

pub fn tree_key(tree: &Value) -> Result<String, EngineError> {
    canonical_json(tree)
}

pub fn key_hash(key: &str) -> String {
    sha256_hex(key.as_bytes())
}

pub fn type_key_of(universe_count: i64, type_tree: &Value) -> Result<String, EngineError> {
    tree_key(&json!([universe_count, type_tree]))
}

pub fn name_tree(dotted: &str) -> Value {
    let mut out = Value::Null;
    for part in dotted.split('.') {
        out = json!([out, part]);
    }
    out
}

pub fn tree_name(mut nt: &Value) -> String {
    let mut parts = Vec::new();
    while let Some(arr) = nt.as_array() {
        if arr.len() == 2 {
            parts.push(value_to_str_lossy(&arr[1]));
            nt = &arr[0];
        } else {
            break;
        }
    }
    parts.reverse();
    parts.join(".")
}

pub fn is_tag(tree: &Value, tag: &str) -> bool {
    tree.as_array()
        .and_then(|a| a.first())
        .and_then(Value::as_str)
        == Some(tag)
}

pub fn app_decomp(mut tree: &Value) -> (&Value, Vec<&Value>) {
    let mut args = Vec::new();
    while let Some(arr) = tree.as_array() {
        if arr.first().and_then(Value::as_str) == Some("@") && arr.len() >= 3 {
            args.push(&arr[2]);
            tree = &arr[1];
        } else {
            break;
        }
    }
    args.reverse();
    (tree, args)
}

pub fn head_name(tree: &Value) -> String {
    let (head, _) = app_decomp(tree);
    if let Some(arr) = head.as_array() {
        if arr.first().and_then(Value::as_str) == Some("c") && arr.len() >= 2 {
            return tree_name(&arr[1]);
        }
    }
    String::new()
}

pub fn leaf_of(dotted: &str) -> &str {
    dotted.rsplit('.').next().unwrap_or("")
}

#[derive(Clone, Debug)]
struct UnaryVarApp {
    func: Value,
    head: String,
    var: i64,
    signature: String,
}

fn unary_var_app(tree: &Value) -> Result<Option<UnaryVarApp>, EngineError> {
    let Some(arr) = tree.as_array() else {
        return Ok(None);
    };
    if arr.first().and_then(Value::as_str) != Some("@") || arr.len() < 3 {
        return Ok(None);
    }
    let Some(var_arr) = arr[2].as_array() else {
        return Ok(None);
    };
    if var_arr.first().and_then(Value::as_str) != Some("v") || var_arr.len() < 2 {
        return Ok(None);
    }
    let Some(var_idx) = var_arr[1].as_i64() else {
        return Ok(None);
    };
    let head = head_name(tree);
    if head.is_empty() {
        return Ok(None);
    }
    let func = arr[1].clone();
    let signature = tree_key(&func)?;
    Ok(Some(UnaryVarApp {
        func,
        head,
        var: var_idx,
        signature,
    }))
}

fn eq_parts(tree: &Value) -> Option<(&Value, &Value, &Value)> {
    let (head, args) = app_decomp(tree);
    let h = head.as_array()?;
    if h.first().and_then(Value::as_str) == Some("c")
        && h.len() >= 2
        && h[1] == json!([null, "Eq"])
        && args.len() == 3
    {
        Some((args[0], args[1], args[2]))
    } else {
        None
    }
}

fn iff_parts(tree: &Value) -> Option<(&Value, &Value)> {
    let (head, args) = app_decomp(tree);
    let h = head.as_array()?;
    if h.first().and_then(Value::as_str) == Some("c")
        && h.len() >= 2
        && h[1] == json!([null, "Iff"])
        && args.len() == 2
    {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn and_parts(tree: &Value) -> Option<(&Value, &Value)> {
    let (head, args) = app_decomp(tree);
    let h = head.as_array()?;
    if h.first().and_then(Value::as_str) == Some("c")
        && h.len() >= 2
        && h[1] == json!([null, "And"])
        && args.len() == 2
    {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn flatten_and<'a>(tree: &'a Value, out: &mut Vec<&'a Value>) {
    if let Some((a, b)) = and_parts(tree) {
        flatten_and(a, out);
        flatten_and(b, out);
    } else {
        out.push(tree);
    }
}

fn has_invalid(tree: &Value) -> bool {
    if is_tag(tree, "invalid") || is_tag(tree, "mvar") {
        return true;
    }
    if let Some(arr) = tree.as_array() {
        return arr.iter().skip(1).any(has_invalid);
    }
    false
}

/// True only when `tree` has a loose bound variable (de Bruijn index at or
/// above the binder depth inside `tree`). Variables bound by binders inside
/// `tree` itself do not count as dependence on an earlier binder.
fn contains_var(tree: &Value) -> bool {
    contains_loose_var(tree, 0)
}

fn contains_loose_var(tree: &Value, depth: i64) -> bool {
    let Some(arr) = tree.as_array() else {
        return false;
    };
    let tag = arr.first().and_then(Value::as_str).unwrap_or("");
    if tag == "v" {
        return match arr.get(1).and_then(Value::as_i64) {
            Some(idx) => idx >= depth,
            // Malformed index: fail closed as dependence.
            None => true,
        };
    }
    let binder_slot = binder_body_position(tag);
    crate::domain::expr::child_positions(tag)
        .iter()
        .any(|&pos| {
            let inner = if Some(pos) == binder_slot {
                depth + 1
            } else {
                depth
            };
            arr.get(pos)
                .is_some_and(|child| contains_loose_var(child, inner))
        })
}

/// Child position that sits under one extra binder, if any.
fn binder_body_position(tag: &str) -> Option<usize> {
    match tag {
        "lam" | "pi" => Some(3),
        "let" => Some(4),
        _ => None,
    }
}

#[derive(Clone, Debug)]
struct Binder {
    position: usize,
    binder_kind: Value,
    domain: Value,
}

fn telescope(mut tree: &Value) -> (Vec<Binder>, &Value) {
    let mut binders = Vec::new();
    while let Some(arr) = tree.as_array() {
        if arr.first().and_then(Value::as_str) == Some("pi") && arr.len() >= 4 {
            binders.push(Binder {
                position: binders.len(),
                binder_kind: arr[1].clone(),
                domain: arr[2].clone(),
            });
            tree = &arr[3];
        } else {
            break;
        }
    }
    (binders, tree)
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct HypothesisEntry {
    pub position: usize,
    pub binder_kind: Value,
    pub domain_head: String,
    pub domain_key: String,
    pub classification: String,
}

fn binder_summary(
    binders: &[Binder],
) -> Result<(Vec<HypothesisEntry>, Vec<HypothesisEntry>), EngineError> {
    let mut hyps = Vec::new();
    let mut restrictions = Vec::new();
    for b in binders {
        let dom = &b.domain;
        let head = head_name(dom);
        let cls = if is_tag(dom, "sort") {
            "type_parameter"
        } else if is_logical_head(&head) || contains_var(dom) {
            "restriction"
        } else {
            "value_or_hypothesis"
        };
        let domain_head = if !head.is_empty() {
            head
        } else {
            dom.as_array()
                .and_then(|a| a.first())
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_owned()
        };
        let entry = HypothesisEntry {
            position: b.position,
            binder_kind: b.binder_kind.clone(),
            domain_head,
            domain_key: tree_key(dom)?,
            classification: cls.to_owned(),
        };
        if cls == "restriction" {
            restrictions.push(entry.clone());
        }
        hyps.push(entry);
    }
    Ok((hyps, restrictions))
}

// ---------------------------------------------------------------------------
// Alias whitelist & subterm indexing (`detect_alias_subterms.py`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
pub struct AliasWhitelist {
    pub mapping: BTreeMap<String, Value>,
    pub max_expansions: usize,
}

pub fn alias_whitelist_from_text(text: &str) -> Result<AliasWhitelist, EngineError> {
    let stripped = text.trim();
    if stripped.starts_with('{') {
        let data: Value = serde_json::from_str(stripped)
            .map_err(|e| EngineError::new("invalid-alias-whitelist", e.to_string()))?;
        let obj = data.as_object().ok_or_else(|| {
            EngineError::new(
                "invalid-alias-whitelist",
                "whitelist JSON must be an object",
            )
        })?;
        if let Some(aliases_val) = obj.get("aliases") {
            let aliases_obj = aliases_val.as_object().ok_or_else(|| {
                EngineError::new("invalid-alias-whitelist", "'aliases' must be an object")
            })?;
            let max_exp = obj
                .get("max_expansions")
                .and_then(Value::as_u64)
                .map(|v| v as usize)
                .unwrap_or(32);
            let mut mapping = BTreeMap::new();
            for (k, v) in aliases_obj {
                mapping.insert(k.clone(), v.clone());
            }
            return Ok(AliasWhitelist {
                mapping,
                max_expansions: max_exp,
            });
        }
        let mut mapping = BTreeMap::new();
        for (k, v) in obj {
            mapping.insert(k.clone(), v.clone());
        }
        return Ok(AliasWhitelist {
            mapping,
            max_expansions: 32,
        });
    }
    let mut mapping = BTreeMap::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let split = split_alias_line(trimmed).ok_or_else(|| {
            EngineError::new(
                "invalid-alias-whitelist",
                format!("bad alias whitelist line: {trimmed:?}"),
            )
        })?;
        mapping.insert(split.0.to_owned(), Value::String(split.1.to_owned()));
    }
    Ok(AliasWhitelist {
        mapping,
        max_expansions: 32,
    })
}

fn split_alias_line(line: &str) -> Option<(&str, &str)> {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\t' || bytes[i] == b'=' {
            let left = line[..i].trim();
            let right = line[i + 1..].trim();
            if !left.is_empty() && !right.is_empty() {
                return Some((left, right));
            }
            return None;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'>' {
            let left = line[..i].trim();
            let right = line[i + 2..].trim();
            if !left.is_empty() && !right.is_empty() {
                return Some((left, right));
            }
            return None;
        }
        i += 1;
    }
    None
}

#[derive(Debug)]
struct AliasExpansion {
    expanded: Option<Value>,
    count: usize,
    truncated: bool,
}

/// Unfold one alias level over expression child positions only
/// (`expr::child_positions`): binder names, `sort` levels, literal payloads,
/// projection struct names and constant level lists are never rewritten.
///
/// Universe levels of the alias occurrence are carried to the target: a name
/// target receives them directly; a tree target receives them on its head
/// constant (the `c` at the end of its application spine) when that constant
/// carries none. Fail closed with `alias-level-conflict` when both carry
/// different non-empty level lists, and with `alias-level-loss` when the
/// occurrence has levels but the tree target has no head constant to hold them.
fn expand_aliases(
    tree: Option<&Value>,
    whitelist: &AliasWhitelist,
    max_expansions: Option<usize>,
) -> Result<AliasExpansion, EngineError> {
    let bound = max_expansions.unwrap_or(whitelist.max_expansions);
    let Some(t) = tree else {
        return Ok(AliasExpansion {
            expanded: None,
            count: 0,
            truncated: false,
        });
    };
    let mut count = 0usize;
    let mut truncated = false;
    fn walk(
        node: &Value,
        wl: &AliasWhitelist,
        bound: usize,
        count: &mut usize,
        truncated: &mut bool,
    ) -> Result<Value, EngineError> {
        let Some(arr) = node.as_array() else {
            return Ok(node.clone());
        };
        let tag = arr.first().and_then(Value::as_str).unwrap_or("");
        if tag == "c" {
            if arr.len() >= 3 {
                let name = tree_name(&arr[1]);
                if let Some(target) = wl.mapping.get(&name) {
                    if *count >= bound {
                        *truncated = true;
                        return Ok(node.clone());
                    }
                    *count += 1;
                    if let Some(target_str) = target.as_str() {
                        return Ok(json!(["c", name_tree(target_str), arr[2]]));
                    }
                    return alias_tree_with_levels(&name, target, &arr[2]);
                }
            }
            return Ok(node.clone());
        }
        let positions = crate::domain::expr::child_positions(tag);
        if positions.is_empty() {
            return Ok(node.clone());
        }
        let mut out = arr.clone();
        for &pos in positions {
            if let Some(child) = arr.get(pos) {
                out[pos] = walk(child, wl, bound, count, truncated)?;
            }
        }
        Ok(Value::Array(out))
    }
    let expanded = walk(t, whitelist, bound, &mut count, &mut truncated)?;
    Ok(AliasExpansion {
        expanded: Some(expanded),
        count,
        truncated,
    })
}

fn levels_are_empty(levels: Option<&Value>) -> bool {
    match levels {
        None | Some(Value::Null) => true,
        Some(Value::Array(items)) => items.is_empty(),
        Some(_) => false,
    }
}

fn alias_tree_with_levels(
    alias: &str,
    target: &Value,
    occ_levels: &Value,
) -> Result<Value, EngineError> {
    if levels_are_empty(Some(occ_levels)) {
        return Ok(target.clone());
    }
    let mut out = target.clone();
    let mut cursor = &mut out;
    loop {
        let tag = cursor
            .as_array()
            .and_then(|a| a.first())
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        match tag.as_str() {
            "@" if cursor.as_array().is_some_and(|a| a.len() >= 3) => {
                cursor = &mut cursor.as_array_mut().expect("checked array")[1];
            }
            "c" if cursor.as_array().is_some_and(|a| a.len() >= 2) => {
                let items = cursor.as_array_mut().expect("checked array");
                if levels_are_empty(items.get(2)) {
                    if items.len() >= 3 {
                        items[2] = occ_levels.clone();
                    } else {
                        items.push(occ_levels.clone());
                    }
                    return Ok(out);
                }
                if items.get(2) == Some(occ_levels) {
                    return Ok(out);
                }
                return Err(EngineError::new(
                    "alias-level-conflict",
                    format!("alias {alias:?} occurrence levels {occ_levels} differ from target head levels {}", items[2]),
                ));
            }
            _ => {
                return Err(EngineError::new(
                    "alias-level-loss",
                    format!("alias {alias:?} occurrence carries levels {occ_levels} but its tree target has no head constant"),
                ));
            }
        }
    }
}

/// Bottom-up collector: returns `(norm, size)` of `tree` normalized at its own
/// root and appends every list-node subterm's own-root `(norm, size)` to `out`.
///
/// Own-root normalization (exact de Bruijn scoping): a `["v", i]` occurrence at
/// local binder depth `l` stays `["v", i]` when `i < l`, otherwise it becomes
/// `["v_free", i - l]`. Each child is normalized once at its own root; when it
/// sits under a binder its `v_free` occurrences are rebound one level
/// (`rebind_one_binder`), and closed children are reused unchanged.
fn normalized_subterms_fast(tree: &Value, out: &mut Vec<(Value, usize)>) -> (Value, usize) {
    let (norm, size, _) = own_root_subterms(tree, out);
    (norm, size)
}

fn own_root_subterms(tree: &Value, out: &mut Vec<(Value, usize)>) -> (Value, usize, bool) {
    let Some(arr) = tree.as_array() else {
        return (tree.clone(), 1, false);
    };
    if arr.is_empty() {
        return (tree.clone(), 1, false);
    }
    let tag = arr[0].as_str().unwrap_or("");
    let (norm, size, loose) = match tag {
        "v" if arr.len() >= 2 => {
            let idx = arr[1].as_i64().unwrap_or(0);
            (json!(["v_free", idx]), 1, true)
        }
        "lam" | "pi" if arr.len() >= 4 => {
            let (n2, s2, l2) = own_root_subterms(&arr[2], out);
            let (n3, s3, l3) = under_binder(&arr[3], out);
            (json!([tag, arr[1], n2, n3]), 1 + s2 + s3, l2 || l3)
        }
        "let" if arr.len() >= 5 => {
            let (n2, s2, l2) = own_root_subterms(&arr[2], out);
            let (n3, s3, l3) = own_root_subterms(&arr[3], out);
            let (n4, s4, l4) = under_binder(&arr[4], out);
            (
                json!(["let", arr[1], n2, n3, n4]),
                1 + s2 + s3 + s4,
                l2 || l3 || l4,
            )
        }
        "@" if arr.len() >= 3 => {
            let (n1, s1, l1) = own_root_subterms(&arr[1], out);
            let (n2, s2, l2) = own_root_subterms(&arr[2], out);
            (json!(["@", n1, n2]), 1 + s1 + s2, l1 || l2)
        }
        "proj" if arr.len() >= 4 => {
            let (n3, s3, l3) = own_root_subterms(&arr[3], out);
            (json!(["proj", arr[1], arr[2], n3]), 1 + s3, l3)
        }
        _ => (tree.clone(), 1, false),
    };
    out.push((norm.clone(), size));
    (norm, size, loose)
}

fn under_binder(child: &Value, out: &mut Vec<(Value, usize)>) -> (Value, usize, bool) {
    let (norm, size, loose) = own_root_subterms(child, out);
    if !loose {
        return (norm, size, false);
    }
    let (rebound, still_loose) = rebind_one_binder(&norm, 0);
    (rebound, size, still_loose)
}

/// Place an own-root norm under one more binder: `v_free 0` at local depth `l`
/// becomes `v l`; `v_free k` (k > 0) becomes `v_free (k - 1)`.
fn rebind_one_binder(norm: &Value, local: i64) -> (Value, bool) {
    let Some(arr) = norm.as_array() else {
        return (norm.clone(), false);
    };
    let tag = arr.first().and_then(Value::as_str).unwrap_or("");
    if tag == "v_free" && arr.len() >= 2 {
        let k = arr[1].as_i64().unwrap_or(0);
        return if k == 0 {
            (json!(["v", local]), false)
        } else {
            (json!(["v_free", k - 1]), true)
        };
    }
    let positions = crate::domain::expr::child_positions(tag);
    if positions.is_empty() {
        return (norm.clone(), false);
    }
    let binder_slot = binder_body_position(tag);
    let mut items = arr.clone();
    let mut loose = false;
    for &pos in positions {
        if let Some(child) = arr.get(pos) {
            let depth = if Some(pos) == binder_slot {
                local + 1
            } else {
                local
            };
            let (rebound, l) = rebind_one_binder(child, depth);
            items[pos] = rebound;
            loose |= l;
        }
    }
    (Value::Array(items), loose)
}

#[derive(Clone, Debug)]
struct SubtermInfo {
    head: String,
    head_type_key: Option<String>,
    size: usize,
    records: BTreeSet<usize>,
}

type RareSubtermsByRecord = (
    BTreeMap<String, SubtermInfo>,
    HashMap<usize, BTreeMap<String, SubtermInfo>>,
);

fn subterm_index(
    records: &[DetectRecord],
    source: &str,
    min_nodes: usize,
    max_nodes: usize,
    exclude_logical: bool,
) -> Result<BTreeMap<String, SubtermInfo>, EngineError> {
    let mut by_name: HashMap<&str, &DetectRecord> = HashMap::new();
    for r in records {
        by_name.insert(r.name.as_str(), r);
    }
    let mut head_tkey_cache: HashMap<String, Option<String>> = HashMap::new();
    let mut index: BTreeMap<String, SubtermInfo> = BTreeMap::new();
    for (i, r) in records.iter().enumerate() {
        let mut trees: Vec<&Value> = Vec::new();
        if (source == "type" || source == "both") && !r.type_tree.is_null() {
            trees.push(&r.type_tree);
        }
        if source == "body" || source == "both" {
            if let Some(ref b) = r.body {
                trees.push(b);
            }
        }
        let mut seen_here: HashSet<String> = HashSet::new();
        for tree in trees {
            let mut subterms = Vec::new();
            let (whole_norm, _) = normalized_subterms_fast(tree, &mut subterms);
            let whole = tree_key(&whole_norm)?;
            for (norm, size) in subterms {
                if !(min_nodes <= size && size <= max_nodes) {
                    continue;
                }
                if tree_key(&norm)? == whole {
                    continue;
                }
                let head = head_name(&norm);
                if exclude_logical && is_logical_head(leaf_of(&head)) {
                    continue;
                }
                if is_tag(&norm, "c") || is_tag(&norm, "v") || is_tag(&norm, "sort") {
                    continue;
                }
                let head_type_key = if let Some(cached) = head_tkey_cache.get(&head) {
                    cached.clone()
                } else {
                    let computed = match by_name.get(head.as_str()) {
                        Some(hr) => Some(type_key_of(hr.universe_count, &hr.type_tree)?),
                        None => None,
                    };
                    head_tkey_cache.insert(head.clone(), computed.clone());
                    computed
                };
                let key = tree_key(&json!([norm, head, head_type_key]))?;
                if !seen_here.insert(key.clone()) {
                    continue;
                }
                let entry = index.entry(key).or_insert_with(|| SubtermInfo {
                    head,
                    head_type_key,
                    size,
                    records: BTreeSet::new(),
                });
                entry.records.insert(i);
            }
        }
    }
    Ok(index)
}

fn shared_rare_by_record(
    records: &[DetectRecord],
    max_df: usize,
    source: &str,
) -> Result<RareSubtermsByRecord, EngineError> {
    let index = subterm_index(records, source, 3, 64, true)?;
    let rare: BTreeMap<String, SubtermInfo> = index
        .into_iter()
        .filter(|(_, info)| (2..=max_df).contains(&info.records.len()))
        .collect();
    let mut per_record: HashMap<usize, BTreeMap<String, SubtermInfo>> = HashMap::new();
    for (key, info) in &rare {
        for &idx in &info.records {
            per_record
                .entry(idx)
                .or_default()
                .insert(key.clone(), info.clone());
        }
    }
    Ok((rare, per_record))
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct SharedSubtermRef {
    pub key: String,
    pub head: String,
    pub df: usize,
    pub size: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct SharedSubtermTypedRef {
    pub key: String,
    pub head: String,
    pub df: usize,
    pub size: usize,
    pub head_type_key: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SubtermPairDto {
    pub left: String,
    pub right: String,
    pub left_file: String,
    pub right_file: String,
    pub shared_subterms: Vec<SharedSubtermTypedRef>,
    pub rarity_score: ExactRational,
    pub same_type: bool,
    pub confidence: String,
}

struct SubtermPairInternal<'a> {
    left: &'a DetectRecord,
    right: &'a DetectRecord,
    shared: Vec<SharedSubtermTypedRef>,
    rarity_score: ExactRational,
    same_type: bool,
}

pub fn subterm_candidate_pairs(
    records: &[DetectRecord],
    max_df: usize,
    require_different_type: bool,
    max_pairs: Option<usize>,
    max_pair_budget: Option<usize>,
) -> Result<Vec<SubtermPairDto>, EngineError> {
    let mut tkeys = Vec::with_capacity(records.len());
    for r in records {
        tkeys.push(type_key_of(r.universe_count, &r.type_tree)?);
    }
    let (index, _) = shared_rare_by_record(records, max_df, "both")?;
    let mut pair_shared: BTreeMap<(usize, usize), BTreeMap<String, SubtermInfo>> = BTreeMap::new();
    let mut budget_hit = false;
    for (key, info) in &index {
        let recs: Vec<usize> = info.records.iter().copied().collect();
        for a_idx in 0..recs.len() {
            for b_idx in (a_idx + 1)..recs.len() {
                let pair = (recs[a_idx], recs[b_idx]);
                if max_pair_budget
                    .is_some_and(|cap| !pair_shared.contains_key(&pair) && pair_shared.len() >= cap)
                {
                    budget_hit = true;
                    break;
                }
                pair_shared
                    .entry(pair)
                    .or_default()
                    .insert(key.clone(), info.clone());
            }
            if budget_hit {
                break;
            }
        }
        if budget_hit {
            break;
        }
    }

    let mut built: Vec<SubtermPairInternal<'_>> = Vec::new();
    for ((i, j), shared_map) in pair_shared {
        let a = &records[i];
        let b = &records[j];
        let same_type = tkeys[i] == tkeys[j]
            && a.universe_count == b.universe_count
            && a.type_tree == b.type_tree;
        if require_different_type && same_type {
            continue;
        }
        let mut score = ExactRational::zero();
        let mut shared = Vec::with_capacity(shared_map.len());
        for (k, v) in shared_map {
            let df = v.records.len();
            score = score.checked_add(ExactRational::new(1, df as i128)?)?;
            shared.push(SharedSubtermTypedRef {
                key: k,
                head: v.head,
                df,
                size: v.size,
                head_type_key: v.head_type_key,
            });
        }
        built.push(SubtermPairInternal {
            left: a,
            right: b,
            shared,
            rarity_score: score,
            same_type,
        });
    }
    built.sort_by(|x, y| {
        y.rarity_score
            .cmp(&x.rarity_score)
            .then_with(|| y.shared.len().cmp(&x.shared.len()))
            .then_with(|| x.left.name.cmp(&y.left.name))
            .then_with(|| x.right.name.cmp(&y.right.name))
            .then_with(|| x.left.file.cmp(&y.left.file))
            .then_with(|| x.right.file.cmp(&y.right.file))
    });
    if let Some(cap) = max_pairs {
        built.truncate(cap);
    }
    Ok(built
        .into_iter()
        .map(|p| SubtermPairDto {
            left: p.left.name.clone(),
            right: p.right.name.clone(),
            left_file: p.left.file.clone(),
            right_file: p.right.file.clone(),
            shared_subterms: p.shared,
            rarity_score: p.rarity_score,
            same_type: p.same_type,
            confidence: CONFIDENCE.to_owned(),
        })
        .collect())
}

// ---------------------------------------------------------------------------
// Python difflib.SequenceMatcher(None, a, b).ratio() & name_similarity
// ---------------------------------------------------------------------------

fn sequence_matcher_ratio(a_str: &str, b_str: &str) -> f64 {
    let a: Vec<char> = a_str.chars().collect();
    let b: Vec<char> = b_str.chars().collect();
    let total_len = a.len() + b.len();
    if total_len == 0 {
        return 1.0;
    }
    let mut b2j: HashMap<char, Vec<usize>> = HashMap::new();
    for (i, &ch) in b.iter().enumerate() {
        b2j.entry(ch).or_default().push(i);
    }
    let mut popular: HashSet<char> = HashSet::new();
    if b.len() >= 200 {
        let ntest = b.len() / 100 + 1;
        for (&ch, idxs) in &b2j {
            if idxs.len() > ntest {
                popular.insert(ch);
            }
        }
        for ch in &popular {
            b2j.remove(ch);
        }
    }

    let find_longest_match =
        |alo: usize, ahi: usize, blo: usize, bhi: usize| -> (usize, usize, usize) {
            let mut besti = alo;
            let mut bestj = blo;
            let mut bestsize = 0usize;
            let mut j2len: HashMap<usize, usize> = HashMap::new();
            for (i, &ch) in a.iter().enumerate().take(ahi).skip(alo) {
                let mut newj2len: HashMap<usize, usize> = HashMap::new();
                if let Some(js) = b2j.get(&ch) {
                    for &j in js {
                        if j < blo {
                            continue;
                        }
                        if j >= bhi {
                            break;
                        }
                        let k = if j > 0 {
                            j2len.get(&(j - 1)).copied().unwrap_or(0) + 1
                        } else {
                            1
                        };
                        newj2len.insert(j, k);
                        if k > bestsize {
                            besti = i + 1 - k;
                            bestj = j + 1 - k;
                            bestsize = k;
                        }
                    }
                }
                j2len = newj2len;
            }
            while besti > alo
                && bestj > blo
                && !popular.contains(&b[bestj - 1])
                && a[besti - 1] == b[bestj - 1]
            {
                besti -= 1;
                bestj -= 1;
                bestsize += 1;
            }
            while besti + bestsize < ahi
                && bestj + bestsize < bhi
                && !popular.contains(&b[bestj + bestsize])
                && a[besti + bestsize] == b[bestj + bestsize]
            {
                bestsize += 1;
            }
            while besti > alo
                && bestj > blo
                && popular.contains(&b[bestj - 1])
                && a[besti - 1] == b[bestj - 1]
            {
                besti -= 1;
                bestj -= 1;
                bestsize += 1;
            }
            while besti + bestsize < ahi
                && bestj + bestsize < bhi
                && popular.contains(&b[bestj + bestsize])
                && a[besti + bestsize] == b[bestj + bestsize]
            {
                bestsize += 1;
            }
            (besti, bestj, bestsize)
        };

    let mut queue = vec![(0usize, a.len(), 0usize, b.len())];
    let mut matches = 0usize;
    while let Some((alo, ahi, blo, bhi)) = queue.pop() {
        let (i, j, k) = find_longest_match(alo, ahi, blo, bhi);
        if k > 0 {
            matches += k;
            if alo < i && blo < j {
                queue.push((alo, i, blo, j));
            }
            if i + k < ahi && j + k < bhi {
                queue.push((i + k, ahi, j + k, bhi));
            }
        }
    }
    2.0 * (matches as f64) / (total_len as f64)
}

fn alpha_tokens(s: &str) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    let bytes = s.as_bytes();
    let mut start: Option<usize> = None;
    for (i, &b) in bytes.iter().enumerate() {
        if b.is_ascii_alphabetic() {
            if start.is_none() {
                start = Some(i);
            }
        } else if let Some(st) = start.take() {
            out.insert(&s[st..i]);
        }
    }
    if let Some(st) = start {
        out.insert(&s[st..]);
    }
    out
}

pub fn name_similarity(a: &str, b: &str) -> f64 {
    let la = leaf_of(a);
    let lb = leaf_of(b);
    let ratio = sequence_matcher_ratio(la, lb);
    let ta = alpha_tokens(la);
    let tb = alpha_tokens(lb);
    let union = ta.union(&tb).count();
    let jaccard = if union > 0 {
        (ta.intersection(&tb).count() as f64) / (union as f64)
    } else {
        0.0
    };
    ratio.max(jaccard)
}

fn round_6(val: f64) -> f64 {
    (val * 1_000_000.0).round_ties_even() / 1_000_000.0
}

// ---------------------------------------------------------------------------
// Candidate pairs & bucketing (`detect_pairs.py`)
// ---------------------------------------------------------------------------

pub fn binom2(n: usize) -> usize {
    if n < 2 {
        0
    } else {
        n * (n - 1) / 2
    }
}

pub fn eligible_pair_count(
    n: usize,
    group_sizes: &[usize],
    mode: &str,
) -> Result<usize, EngineError> {
    if !matches!(mode, "cross" | "within" | "all") {
        return Err(EngineError::new(
            "invalid-mode",
            format!("unknown mode {mode:?}"),
        ));
    }
    if group_sizes.iter().sum::<usize>() != n {
        return Err(EngineError::new(
            "invalid-bucket",
            "group sizes must sum to n",
        ));
    }
    let within: usize = group_sizes.iter().map(|&s| binom2(s)).sum();
    match mode {
        "within" => Ok(within),
        "all" => Ok(binom2(n)),
        _ => Ok(binom2(n).saturating_sub(within)),
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct CandidatePairDto {
    pub left: String,
    pub right: String,
    pub left_file: String,
    pub right_file: String,
    pub left_group: String,
    pub right_group: String,
    pub mode: String,
    pub universe_count: i64,
    pub same_type: bool,
    pub same_body: bool,
    pub same_body_after_alias: bool,
    pub alias_expansions: usize,
    pub alias_truncated: bool,
    pub shared_rare_subterms: Vec<SharedSubtermRef>,
    pub rarity_score: ExactRational,
    pub name_similarity: f64,
    pub type_key_hash: String,
    pub purpose: String,
    pub confidence: String,
}

#[derive(Clone, Debug)]
struct CandidateInternal<'a> {
    left: &'a DetectRecord,
    right: &'a DetectRecord,
    mode: String,
    same_body: bool,
    same_body_after_alias: bool,
    alias_expansions: usize,
    alias_truncated: bool,
    shared_rare_subterms: Vec<SharedSubtermRef>,
    rarity_score: ExactRational,
    name_similarity: f64,
    type_key: String,
}

impl<'a> CandidateInternal<'a> {
    fn cmp_rank(&self, other: &Self) -> std::cmp::Ordering {
        let sb_self = if self.same_body { 0u8 } else { 1u8 };
        let sb_other = if other.same_body { 0u8 } else { 1u8 };
        let sba_self = if self.same_body_after_alias { 0u8 } else { 1u8 };
        let sba_other = if other.same_body_after_alias {
            0u8
        } else {
            1u8
        };
        sb_self
            .cmp(&sb_other)
            .then_with(|| sba_self.cmp(&sba_other))
            .then_with(|| other.rarity_score.cmp(&self.rarity_score))
            .then_with(|| {
                other
                    .shared_rare_subterms
                    .len()
                    .cmp(&self.shared_rare_subterms.len())
            })
            .then_with(|| other.name_similarity.total_cmp(&self.name_similarity))
            .then_with(|| self.left.name.cmp(&other.left.name))
            .then_with(|| self.right.name.cmp(&other.right.name))
            .then_with(|| self.left.file.cmp(&other.left.file))
            .then_with(|| self.right.file.cmp(&other.right.file))
    }

    fn to_dto(&self) -> CandidatePairDto {
        CandidatePairDto {
            left: self.left.name.clone(),
            right: self.right.name.clone(),
            left_file: self.left.file.clone(),
            right_file: self.right.file.clone(),
            left_group: group_of(self.left),
            right_group: group_of(self.right),
            mode: self.mode.clone(),
            universe_count: self.left.universe_count,
            same_type: true,
            same_body: self.same_body,
            same_body_after_alias: self.same_body_after_alias,
            alias_expansions: self.alias_expansions,
            alias_truncated: self.alias_truncated,
            shared_rare_subterms: self.shared_rare_subterms.clone(),
            rarity_score: self.rarity_score,
            name_similarity: round_6(self.name_similarity),
            type_key_hash: key_hash(&self.type_key),
            purpose: "definitional-equality candidate for Lean rfl replay".to_owned(),
            confidence: CONFIDENCE.to_owned(),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct BucketStatsDto {
    pub type_key_hash: String,
    pub bucket_size: usize,
    pub total_pairs: usize,
    pub emitted_pairs: usize,
    pub omitted_pairs: usize,
    pub incomplete: bool,
    pub scores_evaluated: usize,
    pub postings_visited: usize,
    pub eligible_pairs: usize,
    pub visited_pairs: usize,
    pub generated_candidates: usize,
    pub duplicate_candidates: usize,
    pub verified_pairs: usize,
    pub retrieval: String,
    pub omitted_establishes_inequivalence: bool,
}

#[derive(Clone, Debug)]
struct BucketStatsInternal {
    type_key: String,
    dto: BucketStatsDto,
}

struct CandidateContext<'a> {
    mode: &'a str,
    tkey: &'a str,
    expanded_body: &'a [Option<Value>],
    alias_meta: &'a [(usize, bool)],
    rare_per_record: &'a HashMap<usize, BTreeMap<String, SubtermInfo>>,
}

fn candidate_from_pair<'a>(
    a: &'a DetectRecord,
    b: &'a DetectRecord,
    idx_a: usize,
    idx_b: usize,
    ctx: &CandidateContext<'_>,
) -> Result<Option<CandidateInternal<'a>>, EngineError> {
    let ga = group_of(a);
    let gb = group_of(b);
    if ctx.mode == "cross" && ga == gb {
        return Ok(None);
    }
    if ctx.mode == "within" && ga != gb {
        return Ok(None);
    }
    let ((left, il), (right, ir)) =
        if (a.name.as_str(), a.file.as_str()) <= (b.name.as_str(), b.file.as_str()) {
            ((a, idx_a), (b, idx_b))
        } else {
            ((b, idx_b), (a, idx_a))
        };
    let same_body = matches!((&left.body, &right.body), (Some(lb), Some(rb)) if lb == rb);
    let same_alias = matches!(
        (&ctx.expanded_body[il], &ctx.expanded_body[ir]),
        (Some(lb), Some(rb)) if lb == rb
    );
    let mut shared = Vec::new();
    let mut rarity = ExactRational::zero();
    if let (Some(ml), Some(mr)) = (ctx.rare_per_record.get(&il), ctx.rare_per_record.get(&ir)) {
        for (k, info) in ml {
            if mr.contains_key(k) {
                let df = info.records.len();
                rarity = rarity.checked_add(ExactRational::new(1, df as i128)?)?;
                shared.push(SharedSubtermRef {
                    key: k.clone(),
                    head: info.head.clone(),
                    df,
                    size: info.size,
                });
            }
        }
    }
    Ok(Some(CandidateInternal {
        left,
        right,
        mode: ctx.mode.to_owned(),
        same_body,
        same_body_after_alias: same_alias,
        alias_expansions: ctx.alias_meta[il].0 + ctx.alias_meta[ir].0,
        alias_truncated: ctx.alias_meta[il].1 || ctx.alias_meta[ir].1,
        shared_rare_subterms: shared,
        rarity_score: rarity,
        name_similarity: name_similarity(&left.name, &right.name),
        type_key: ctx.tkey.to_owned(),
    }))
}

#[derive(Default)]
struct IndexedAccounting {
    scores_evaluated: usize,
    postings_visited: usize,
    visited_pairs: usize,
    duplicate_candidates: usize,
}

struct IndexedBucketState<'a, 'b> {
    seen: HashSet<(String, String, String, String)>,
    built: Vec<CandidateInternal<'a>>,
    scores: usize,
    visited: usize,
    duplicates: usize,
    rejected: usize,
    postings: usize,
    mode: &'b str,
    tkey: &'b str,
    expanded_body: &'b [Option<Value>],
    alias_meta: &'b [(usize, bool)],
    rare_per_record: &'b HashMap<usize, BTreeMap<String, SubtermInfo>>,
    pair_cap: Option<usize>,
    score_cap: Option<usize>,
}

impl<'a, 'b> IndexedBucketState<'a, 'b> {
    fn room(&self) -> bool {
        let charged = self.scores + self.duplicates + self.rejected;
        if self.score_cap.is_some_and(|cap| charged >= cap) {
            return false;
        }
        if self.pair_cap.is_some_and(|cap| self.built.len() >= cap) {
            return false;
        }
        true
    }

    fn take(
        &mut self,
        a: (usize, &'a DetectRecord),
        b: (usize, &'a DetectRecord),
    ) -> Result<bool, EngineError> {
        if !self.room() {
            return Ok(false);
        }
        let ((la, ia), (rb, ib)) =
            if (a.1.name.as_str(), a.1.file.as_str()) <= (b.1.name.as_str(), b.1.file.as_str()) {
                ((a.1, a.0), (b.1, b.0))
            } else {
                ((b.1, b.0), (a.1, a.0))
            };
        let ident = (
            la.name.clone(),
            la.file.clone(),
            rb.name.clone(),
            rb.file.clone(),
        );
        self.visited += 1;
        if !self.seen.insert(ident) {
            self.duplicates += 1;
            return Ok(self.room());
        }
        let ctx = CandidateContext {
            mode: self.mode,
            tkey: self.tkey,
            expanded_body: self.expanded_body,
            alias_meta: self.alias_meta,
            rare_per_record: self.rare_per_record,
        };
        if let Some(cand) = candidate_from_pair(la, rb, ia, ib, &ctx)? {
            self.scores += 1;
            self.built.push(cand);
        } else {
            self.rejected += 1;
        }
        Ok(self.room())
    }
}

#[allow(clippy::too_many_arguments)]
fn indexed_bucket_pairs<'a>(
    group: &[(usize, &'a DetectRecord)],
    grouped: &BTreeMap<String, Vec<(usize, &'a DetectRecord)>>,
    mode: &str,
    tkey: &str,
    expanded_body: &[Option<Value>],
    alias_meta: &[(usize, bool)],
    rare_per_record: &HashMap<usize, BTreeMap<String, SubtermInfo>>,
    pair_cap: Option<usize>,
    score_cap: Option<usize>,
    posting_cap: usize,
) -> Result<(Vec<CandidateInternal<'a>>, IndexedAccounting), EngineError> {
    let mut state = IndexedBucketState {
        seen: HashSet::new(),
        built: Vec::new(),
        scores: 0,
        visited: 0,
        duplicates: 0,
        rejected: 0,
        postings: 0,
        mode,
        tkey,
        expanded_body,
        alias_meta,
        rare_per_record,
        pair_cap,
        score_cap,
    };

    // 1. Same-body postings of size >= 2
    let mut by_body: HashMap<String, Vec<(usize, &'a DetectRecord)>> = HashMap::new();
    // Postings use the alias-expanded body; with no whitelist it is the body.
    for &(idx, rec) in group {
        if let Some(Some(b)) = expanded_body.get(idx) {
            by_body.entry(tree_key(b)?).or_default().push((idx, rec));
        }
    }
    let mut body_groups: Vec<(String, Vec<(usize, &'a DetectRecord)>)> =
        by_body.into_iter().filter(|(_, v)| v.len() >= 2).collect();
    body_groups.sort_by(|a, b| a.1.len().cmp(&b.1.len()).then_with(|| a.0.cmp(&b.0)));
    for (_, mut members) in body_groups {
        if !state.room() || state.postings >= posting_cap {
            break;
        }
        state.postings += 1;
        members.sort_by(|a, b| {
            a.1.name
                .cmp(&b.1.name)
                .then_with(|| a.1.file.cmp(&b.1.file))
        });
        for i in 0..members.len() {
            for j in (i + 1)..members.len() {
                if !state.take(members[i], members[j])? {
                    break;
                }
            }
            if !state.room() {
                break;
            }
        }
    }

    // 2. Rare-subterm postings
    if state.room() {
        let mut posting: HashMap<String, Vec<(usize, &'a DetectRecord)>> = HashMap::new();
        for &(idx, rec) in group {
            if let Some(map) = rare_per_record.get(&idx) {
                for key in map.keys() {
                    posting.entry(key.clone()).or_default().push((idx, rec));
                }
            }
        }
        let mut rare_groups: Vec<(String, Vec<(usize, &'a DetectRecord)>)> =
            posting.into_iter().filter(|(_, v)| v.len() >= 2).collect();
        rare_groups.sort_by(|a, b| a.1.len().cmp(&b.1.len()).then_with(|| a.0.cmp(&b.0)));
        for (_, mut members) in rare_groups {
            if !state.room() || state.postings >= posting_cap {
                break;
            }
            state.postings += 1;
            members.sort_by(|a, b| {
                a.1.name
                    .cmp(&b.1.name)
                    .then_with(|| a.1.file.cmp(&b.1.file))
            });
            for i in 0..members.len() {
                for j in (i + 1)..members.len() {
                    if !state.take(members[i], members[j])? {
                        break;
                    }
                }
                if !state.room() {
                    break;
                }
            }
        }
    }

    // 3. Group postings
    if state.room() {
        let names: Vec<&String> = grouped.keys().collect();
        let mut sections: Vec<(&str, &str)> = Vec::new();
        match mode {
            "within" => {
                for n in &names {
                    sections.push((n.as_str(), n.as_str()));
                }
            }
            "cross" => {
                for i in 0..names.len() {
                    for j in (i + 1)..names.len() {
                        sections.push((names[i].as_str(), names[j].as_str()));
                    }
                }
            }
            _ => {
                for i in 0..names.len() {
                    for j in i..names.len() {
                        sections.push((names[i].as_str(), names[j].as_str()));
                    }
                }
            }
        }
        for (ln, rn) in sections {
            if !state.room() || state.postings >= posting_cap {
                break;
            }
            state.postings += 1;
            let mut left_members = grouped.get(ln).cloned().unwrap_or_default();
            left_members.sort_by(|a, b| {
                a.1.name
                    .cmp(&b.1.name)
                    .then_with(|| a.1.file.cmp(&b.1.file))
            });
            if ln == rn {
                for i in 0..left_members.len() {
                    for j in (i + 1)..left_members.len() {
                        if !state.take(left_members[i], left_members[j])? {
                            break;
                        }
                    }
                    if !state.room() {
                        break;
                    }
                }
            } else {
                let mut right_members = grouped.get(rn).cloned().unwrap_or_default();
                right_members.sort_by(|a, b| {
                    a.1.name
                        .cmp(&b.1.name)
                        .then_with(|| a.1.file.cmp(&b.1.file))
                });
                for &a in &left_members {
                    for &b in &right_members {
                        if !state.take(a, b)? {
                            break;
                        }
                    }
                    if !state.room() {
                        break;
                    }
                }
            }
        }
    }

    Ok((
        state.built,
        IndexedAccounting {
            scores_evaluated: state.scores,
            postings_visited: state.postings,
            visited_pairs: state.visited,
            duplicate_candidates: state.duplicates,
        },
    ))
}

struct BucketPairsResult<'a> {
    pairs: Vec<CandidateInternal<'a>>,
    buckets: Vec<BucketStatsInternal>,
    total_pairs: usize,
    emitted_pairs: usize,
    omitted_pairs: usize,
    incomplete: bool,
    eligible_pairs: usize,
    visited_pairs: usize,
    generated_candidates: usize,
    duplicate_candidates: usize,
    verified_pairs: usize,
    scores_evaluated: usize,
    postings_visited: usize,
    incomplete_recall: bool,
    omitted_establishes_inequivalence: bool,
    retrieval: String,
}

fn bucket_pairs<'a>(
    records: &'a [DetectRecord],
    mode: &str,
    max_pairs_per_bucket: Option<usize>,
    aliases: Option<&AliasWhitelist>,
    max_rare_df: usize,
    max_scores: Option<usize>,
    max_postings: Option<usize>,
) -> Result<BucketPairsResult<'a>, EngineError> {
    if !matches!(mode, "cross" | "within" | "all") {
        return Err(EngineError::new(
            "invalid-mode",
            format!("unknown mode {mode:?}"),
        ));
    }
    let eligible: Vec<&DetectRecord> = records
        .iter()
        .filter(|r| matches!(r.kind.as_str(), "def" | "definition") && !is_match_helper(&r.name))
        .collect();
    let eligible_owned: Vec<DetectRecord> = eligible.iter().map(|&r| r.clone()).collect();

    let mut expanded_type: Vec<Value> = Vec::with_capacity(eligible.len());
    let mut expanded_body: Vec<Option<Value>> = Vec::with_capacity(eligible.len());
    let mut alias_meta: Vec<(usize, bool)> = Vec::with_capacity(eligible.len());
    for r in &eligible {
        if let Some(wl) = aliases {
            let et = expand_aliases(Some(&r.type_tree), wl, None)?;
            let eb = expand_aliases(r.body.as_ref(), wl, None)?;
            expanded_type.push(et.expanded.unwrap_or(Value::Null));
            expanded_body.push(eb.expanded);
            alias_meta.push((et.count + eb.count, et.truncated || eb.truncated));
        } else {
            expanded_type.push(r.type_tree.clone());
            expanded_body.push(r.body.clone());
            alias_meta.push((0, false));
        }
    }

    // Rare subterms are indexed over the alias-expanded trees, so an alias
    // whitelist affects retrieval and rarity exactly as it affects bucketing.
    let expanded_owned: Vec<DetectRecord> = eligible_owned
        .iter()
        .enumerate()
        .map(|(idx, r)| DetectRecord {
            type_tree: expanded_type[idx].clone(),
            body: expanded_body[idx].clone(),
            ..r.clone()
        })
        .collect();
    let (_, rare_per_record) = shared_rare_by_record(&expanded_owned, max_rare_df, "body")?;

    let mut by_hash: BTreeMap<String, Vec<(usize, &'a DetectRecord)>> = BTreeMap::new();
    let mut tkeys: Vec<String> = Vec::with_capacity(eligible.len());
    for (idx, r) in eligible.iter().enumerate() {
        let tk = type_key_of(r.universe_count, &expanded_type[idx])?;
        let kh = key_hash(&tk);
        tkeys.push(tk);
        by_hash.entry(kh).or_default().push((idx, *r));
    }

    let mut pairs: Vec<CandidateInternal<'a>> = Vec::new();
    let mut buckets: Vec<BucketStatsInternal> = Vec::new();

    for (_h, items) in by_hash {
        let mut by_key: BTreeMap<String, Vec<(usize, &'a DetectRecord)>> = BTreeMap::new();
        for (idx, r) in items {
            by_key.entry(tkeys[idx].clone()).or_default().push((idx, r));
        }
        for (tkey, group) in by_key {
            if group.len() < 2 {
                continue;
            }
            let first_idx = group[0].0;
            for &(ri, r) in &group[1..] {
                if r.universe_count != group[0].1.universe_count
                    || expanded_type[ri] != expanded_type[first_idx]
                {
                    return Err(EngineError::new(
                        "bucket-key-collision",
                        format!("type key {tkey} matched distinct structures"),
                    ));
                }
            }
            let mut grouped: BTreeMap<String, Vec<(usize, &'a DetectRecord)>> = BTreeMap::new();
            for &(idx, r) in &group {
                grouped.entry(group_of(r)).or_default().push((idx, r));
            }
            let sizes: Vec<usize> = grouped.values().map(Vec::len).collect();
            let eligible_n = eligible_pair_count(group.len(), &sizes, mode)?;
            if eligible_n == 0 {
                continue;
            }
            let score_cap = max_scores.or(max_pairs_per_bucket);
            let pair_cap = max_pairs_per_bucket;
            let use_index = max_postings == Some(0)
                || pair_cap.is_some_and(|cap| eligible_n > cap)
                || score_cap.is_some_and(|cap| eligible_n > cap);
            if !use_index {
                let mut sorted_group = group.clone();
                sorted_group.sort_by(|a, b| {
                    a.1.name
                        .cmp(&b.1.name)
                        .then_with(|| a.1.file.cmp(&b.1.file))
                });
                let mut bucket_list = Vec::new();
                let ctx = CandidateContext {
                    mode,
                    tkey: &tkey,
                    expanded_body: &expanded_body,
                    alias_meta: &alias_meta,
                    rare_per_record: &rare_per_record,
                };
                for i in 0..sorted_group.len() {
                    for j in (i + 1)..sorted_group.len() {
                        let (ia, a) = sorted_group[i];
                        let (ib, b) = sorted_group[j];
                        if let Some(cand) = candidate_from_pair(a, b, ia, ib, &ctx)? {
                            bucket_list.push(cand);
                        }
                    }
                }
                bucket_list.sort_by(CandidateInternal::cmp_rank);
                let total = bucket_list.len();
                if total != eligible_n {
                    return Err(EngineError::new(
                        "pair-count-mismatch",
                        "exhaustive pair count disagrees with the binomial total",
                    ));
                }
                if total > 0 {
                    buckets.push(BucketStatsInternal {
                        type_key: tkey.clone(),
                        dto: BucketStatsDto {
                            type_key_hash: key_hash(&tkey),
                            bucket_size: group.len(),
                            total_pairs: total,
                            emitted_pairs: total,
                            omitted_pairs: 0,
                            incomplete: false,
                            scores_evaluated: total,
                            postings_visited: 1,
                            eligible_pairs: total,
                            visited_pairs: total,
                            generated_candidates: total,
                            duplicate_candidates: 0,
                            verified_pairs: 0,
                            retrieval: "exhaustive-reference".to_owned(),
                            omitted_establishes_inequivalence: false,
                        },
                    });
                    pairs.extend(bucket_list);
                }
                continue;
            }

            let posting_cap =
                max_postings.unwrap_or_else(|| 64usize.max(score_cap.unwrap_or(0) * 8));
            let (mut built, accounting) = indexed_bucket_pairs(
                &group,
                &grouped,
                mode,
                &tkey,
                &expanded_body,
                &alias_meta,
                &rare_per_record,
                pair_cap,
                score_cap,
                posting_cap,
            )?;
            built.sort_by(CandidateInternal::cmp_rank);
            let emitted_n = built.len();
            let omitted = eligible_n.saturating_sub(emitted_n);
            let incomplete = omitted > 0;
            buckets.push(BucketStatsInternal {
                type_key: tkey.clone(),
                dto: BucketStatsDto {
                    type_key_hash: key_hash(&tkey),
                    bucket_size: group.len(),
                    total_pairs: eligible_n,
                    emitted_pairs: emitted_n,
                    omitted_pairs: omitted,
                    incomplete,
                    scores_evaluated: accounting.scores_evaluated,
                    postings_visited: accounting.postings_visited,
                    eligible_pairs: eligible_n,
                    visited_pairs: accounting.visited_pairs,
                    generated_candidates: emitted_n,
                    duplicate_candidates: accounting.duplicate_candidates,
                    verified_pairs: 0,
                    retrieval: "indexed".to_owned(),
                    omitted_establishes_inequivalence: false,
                },
            });
            pairs.extend(built);
        }
    }

    pairs.sort_by(CandidateInternal::cmp_rank);
    buckets.sort_by(|a, b| a.type_key.cmp(&b.type_key));

    let total_pairs: usize = buckets.iter().map(|b| b.dto.total_pairs).sum();
    let emitted_pairs = pairs.len();
    let omitted_pairs: usize = buckets.iter().map(|b| b.dto.omitted_pairs).sum();
    let incomplete = buckets.iter().any(|b| b.dto.incomplete);
    let eligible_pairs: usize = buckets.iter().map(|b| b.dto.eligible_pairs).sum();
    let visited_pairs: usize = buckets.iter().map(|b| b.dto.visited_pairs).sum();
    let generated_candidates: usize = buckets.iter().map(|b| b.dto.generated_candidates).sum();
    let duplicate_candidates: usize = buckets.iter().map(|b| b.dto.duplicate_candidates).sum();
    let scores_evaluated: usize = buckets.iter().map(|b| b.dto.scores_evaluated).sum();
    let postings_visited: usize = buckets.iter().map(|b| b.dto.postings_visited).sum();
    let retrieval = if buckets.iter().any(|b| b.dto.retrieval == "indexed") {
        "indexed".to_owned()
    } else {
        "exhaustive-reference".to_owned()
    };

    Ok(BucketPairsResult {
        pairs,
        buckets,
        total_pairs,
        emitted_pairs,
        omitted_pairs,
        incomplete,
        eligible_pairs,
        visited_pairs,
        generated_candidates,
        duplicate_candidates,
        verified_pairs: 0,
        scores_evaluated,
        postings_visited,
        incomplete_recall: incomplete,
        omitted_establishes_inequivalence: false,
        retrieval,
    })
}

// ---------------------------------------------------------------------------
// Law detection (`detect_laws.py`)
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct LawHitDto {
    pub law: String,
    pub pilot_role: Option<String>,
    pub operation: String,
    pub subject_operation: String,
    pub theorem: String,
    pub file: String,
    pub hypotheses: Vec<HypothesisEntry>,
    pub direction: String,
    pub universe_count: i64,
    pub domain_restrictions: Vec<HypothesisEntry>,
    pub parameter_substitution: BTreeMap<String, i64>,
    pub substitution_signature: String,
    pub join_key: (String, String),
    pub confidence: String,
    pub relation: Option<String>,
    pub relation_signature: Option<String>,
    pub inner_operation: Option<String>,
    pub decoder: Option<String>,
    pub readout: Option<String>,
    pub transformation: Option<String>,
    pub combiner: Option<String>,
    pub condition_heads: Vec<String>,
    pub evidence: Vec<String>,
    pub extra: BTreeMap<String, Value>,
}

impl LawHitDto {
    fn join_key_pair(&self) -> (&str, &str) {
        (
            self.subject_operation.as_str(),
            self.substitution_signature.as_str(),
        )
    }
}

struct HitBuilder<'a> {
    r: &'a DetectRecord,
    binders: &'a [Binder],
    law: &'a str,
    operation: String,
    subject: String,
    direction: String,
    substitution: BTreeMap<String, i64>,
    signature: String,
}

impl<'a> HitBuilder<'a> {
    fn build(self) -> Result<LawHitDto, EngineError> {
        let (hyps, restrictions) = binder_summary(self.binders)?;
        let join_key = (self.subject.clone(), self.signature.clone());
        Ok(LawHitDto {
            law: self.law.to_owned(),
            pilot_role: pilot_role_for(self.law).map(str::to_owned),
            operation: self.operation,
            subject_operation: self.subject,
            theorem: self.r.name.clone(),
            file: self.r.file.clone(),
            hypotheses: hyps,
            direction: self.direction,
            universe_count: self.r.universe_count,
            domain_restrictions: restrictions,
            parameter_substitution: self.substitution,
            substitution_signature: self.signature,
            join_key,
            confidence: CONFIDENCE.to_owned(),
            relation: None,
            relation_signature: None,
            inner_operation: None,
            decoder: None,
            readout: None,
            transformation: None,
            combiner: None,
            condition_heads: Vec::new(),
            evidence: vec![self.r.name.clone()],
            extra: BTreeMap::new(),
        })
    }
}

fn relation_info(
    tree: &Value,
    x: i64,
    y: i64,
) -> Result<(Option<String>, Option<String>, &'static str), EngineError> {
    let (head, args) = app_decomp(tree);
    let head_name_ = match head.as_array() {
        Some(h) if h.first().and_then(Value::as_str) == Some("c") && h.len() >= 2 => {
            tree_name(&h[1])
        }
        _ => String::new(),
    };
    if head_name_.is_empty() {
        return Ok((None, None, "other"));
    }
    let mut shape = "other";
    if args.len() >= 2 {
        if let (Some(a1), Some(a2)) = (
            args[args.len() - 2].as_array(),
            args[args.len() - 1].as_array(),
        ) {
            if a1.first().and_then(Value::as_str) == Some("v")
                && a2.first().and_then(Value::as_str) == Some("v")
                && a1.len() >= 2
                && a2.len() >= 2
            {
                if let (Some(v1), Some(v2)) = (a1[1].as_i64(), a2[1].as_i64()) {
                    if (v1, v2) == (x, y) {
                        shape = "binary_xy";
                    } else if (v1, v2) == (y, x) {
                        shape = "binary_yx";
                    }
                }
            }
        }
    }
    let params = if shape != "other" {
        &args[..args.len() - 2]
    } else {
        &args[..]
    };
    let mut sig_tree = head.clone();
    for p in params {
        sig_tree = json!(["@", sig_tree, p]);
    }
    Ok((Some(head_name_), Some(tree_key(&sig_tree)?), shape))
}

fn classifier_from_iff(
    r: &DetectRecord,
    binders: &[Binder],
    sides: [&Value; 2],
    direction_prefix: &str,
) -> Result<Vec<LawHitDto>, EngineError> {
    let mut hits = Vec::new();
    for idx in 0..2 {
        let Some((_ty, lhs, rhs)) = eq_parts(sides[idx]) else {
            continue;
        };
        let (Some(a), Some(b)) = (unary_var_app(lhs)?, unary_var_app(rhs)?) else {
            continue;
        };
        if a.signature != b.signature || a.var == b.var {
            continue;
        }
        let other = sides[1 - idx];
        let (rel_name, rel_sig, rel_shape) = relation_info(other, a.var, b.var)?;
        let mut sub = BTreeMap::new();
        sub.insert("x".to_owned(), a.var);
        sub.insert("y".to_owned(), b.var);
        let mut hit = HitBuilder {
            r,
            binders,
            law: "classification",
            operation: a.head.clone(),
            subject: a.head,
            direction: format!(
                "{direction_prefix}_eq_{}",
                if idx == 0 { "left" } else { "right" }
            ),
            substitution: sub,
            signature: a.signature,
        }
        .build()?;
        hit.relation = rel_name;
        hit.relation_signature = rel_sig;
        hit.extra.insert(
            "relation_shape".to_owned(),
            Value::String(rel_shape.to_owned()),
        );
        hits.push(hit);
    }
    Ok(hits)
}

fn acceptance(tree: &Value) -> Result<Option<UnaryVarApp>, EngineError> {
    if let Some((_ty, lhs, rhs)) = eq_parts(tree) {
        for (cand, other) in [(lhs, rhs), (rhs, lhs)] {
            if let Some(arr) = other.as_array() {
                if arr.first().and_then(Value::as_str) == Some("c")
                    && arr.len() >= 2
                    && is_true_leaf(leaf_of(&tree_name(&arr[1])))
                {
                    if let Some(u) = unary_var_app(cand)? {
                        return Ok(Some(u));
                    }
                }
            }
        }
        return Ok(None);
    }
    if let Some(u) = unary_var_app(tree)? {
        if is_accept_leaf(leaf_of(&u.head)) {
            return Ok(Some(u));
        }
    }
    Ok(None)
}

fn certificate_from_iff(
    r: &DetectRecord,
    binders: &[Binder],
    sides: [&Value; 2],
) -> Result<Vec<LawHitDto>, EngineError> {
    let mut hits = Vec::new();
    for idx in 0..2 {
        let Some(acc) = acceptance(sides[idx])? else {
            continue;
        };
        let other = sides[1 - idx];
        if acceptance(other)?.is_some() {
            continue;
        }
        if let Some((_ty, lhs, rhs)) = eq_parts(other) {
            if let (Some(a), Some(b)) = (unary_var_app(lhs)?, unary_var_app(rhs)?) {
                if a.signature == b.signature {
                    continue;
                }
            }
        }
        let mut conjuncts = Vec::new();
        flatten_and(other, &mut conjuncts);
        let condition_heads: Vec<String> = conjuncts
            .iter()
            .map(|c| {
                let hn = head_name(c);
                if !hn.is_empty() {
                    hn
                } else {
                    c.as_array()
                        .and_then(|a| a.first())
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_owned()
                }
            })
            .collect();
        let mut sub = BTreeMap::new();
        sub.insert("x".to_owned(), acc.var);
        let mut hit = HitBuilder {
            r,
            binders,
            law: "certificate_validation",
            operation: acc.head.clone(),
            subject: acc.head,
            direction: format!("iff_accept_{}", if idx == 0 { "left" } else { "right" }),
            substitution: sub,
            signature: acc.signature,
        }
        .build()?;
        hit.condition_heads = condition_heads;
        hit.extra
            .insert("condition_count".to_owned(), json!(conjuncts.len()));
        hit.extra
            .insert("conditions_key".to_owned(), Value::String(tree_key(other)?));
        hits.push(hit);
    }
    Ok(hits)
}

fn eq_laws(
    r: &DetectRecord,
    binders: &[Binder],
    lhs: &Value,
    rhs: &Value,
) -> Result<Vec<LawHitDto>, EngineError> {
    let mut hits = Vec::new();
    for (orient, (a_tree, b_tree)) in [(lhs, rhs), (rhs, lhs)].into_iter().enumerate() {
        let direction = if orient == 0 {
            "eq_forward"
        } else {
            "eq_reverse"
        };
        let (_head_a, args_a) = app_decomp(a_tree);
        let head_a_name = head_name(a_tree);
        if !head_a_name.is_empty() && args_a.len() >= 2 {
            let u_last = unary_var_app(args_a[args_a.len() - 1])?;
            let u_prev = unary_var_app(args_a[args_a.len() - 2])?;
            if let (Some(u_last), Some(u_prev)) = (u_last, u_prev) {
                if u_last.signature == u_prev.signature {
                    if let Some(b_arr) = b_tree.as_array() {
                        if b_arr.first().and_then(Value::as_str) == Some("@")
                            && b_arr.len() >= 3
                            && !is_tag(&b_arr[2], "v")
                            && tree_key(&b_arr[1])? == u_last.signature
                        {
                            let inner = &b_arr[2];
                            let inner_head = head_name(inner);
                            let (_ih, inner_args) = app_decomp(inner);
                            if !inner_head.is_empty() && inner_args.len() >= 2 {
                                let ia2 = inner_args[inner_args.len() - 2];
                                let ia1 = inner_args[inner_args.len() - 1];
                                if is_tag(ia2, "v")
                                    && is_tag(ia1, "v")
                                    && ia2
                                        .as_array()
                                        .and_then(|a| a.get(1))
                                        .and_then(Value::as_i64)
                                        == Some(u_prev.var)
                                    && ia1
                                        .as_array()
                                        .and_then(|a| a.get(1))
                                        .and_then(Value::as_i64)
                                        == Some(u_last.var)
                                {
                                    let mut sub = BTreeMap::new();
                                    sub.insert("x".to_owned(), u_prev.var);
                                    sub.insert("y".to_owned(), u_last.var);
                                    let mut hit = HitBuilder {
                                        r,
                                        binders,
                                        law: "binary_transport",
                                        operation: u_last.head.clone(),
                                        subject: u_last.head,
                                        direction: direction.to_owned(),
                                        substitution: sub,
                                        signature: u_last.signature,
                                    }
                                    .build()?;
                                    hit.combiner = Some(head_a_name);
                                    hit.extra.insert(
                                        "inner_operation".to_owned(),
                                        Value::String(inner_head),
                                    );
                                    hits.push(hit);
                                }
                            }
                        }
                    }
                }
            }
        }

        if let Some(b_unary) = unary_var_app(b_tree)? {
            if let Some(a_arr) = a_tree.as_array() {
                if a_arr.first().and_then(Value::as_str) == Some("@")
                    && a_arr.len() >= 3
                    && tree_key(&a_arr[1])? == b_unary.signature
                {
                    if let Some(inner) = unary_var_app(&a_arr[2])? {
                        if inner.var == b_unary.var {
                            if inner.signature == b_unary.signature {
                                let mut sub = BTreeMap::new();
                                sub.insert("x".to_owned(), b_unary.var);
                                hits.push(
                                    HitBuilder {
                                        r,
                                        binders,
                                        law: "idempotence",
                                        operation: b_unary.head.clone(),
                                        subject: b_unary.head,
                                        direction: direction.to_owned(),
                                        substitution: sub,
                                        signature: b_unary.signature,
                                    }
                                    .build()?,
                                );
                            } else {
                                let mut sub = BTreeMap::new();
                                sub.insert("x".to_owned(), b_unary.var);
                                let mut hit = HitBuilder {
                                    r,
                                    binders,
                                    law: "readout_preservation",
                                    operation: b_unary.head.clone(),
                                    subject: inner.head.clone(),
                                    direction: direction.to_owned(),
                                    substitution: sub,
                                    signature: inner.signature,
                                }
                                .build()?;
                                hit.inner_operation = Some(inner.head);
                                hit.readout = Some(b_unary.head);
                                hit.extra.insert(
                                    "operation_signature".to_owned(),
                                    Value::String(b_unary.signature),
                                );
                                hits.push(hit);
                            }
                            continue;
                        }
                    }
                }
            }
        }

        let dec_head = head_name(a_tree);
        if is_tag(a_tree, "@") && !dec_head.is_empty() {
            if let Some(a_arr) = a_tree.as_array() {
                if a_arr.len() >= 3 {
                    if let Some(inner) = unary_var_app(&a_arr[2])? {
                        let decoder_sig = tree_key(&a_arr[1])?;
                        if is_tag(b_tree, "v")
                            && b_tree
                                .as_array()
                                .and_then(|a| a.get(1))
                                .and_then(Value::as_i64)
                                == Some(inner.var)
                        {
                            let mut sub = BTreeMap::new();
                            sub.insert("x".to_owned(), inner.var);
                            let mut hit = HitBuilder {
                                r,
                                binders,
                                law: "reconstruction",
                                operation: inner.head.clone(),
                                subject: inner.head,
                                direction: direction.to_owned(),
                                substitution: sub,
                                signature: inner.signature,
                            }
                            .build()?;
                            hit.decoder = Some(dec_head);
                            hit.extra
                                .insert("decoder_signature".to_owned(), Value::String(decoder_sig));
                            hit.extra.insert(
                                "recovered".to_owned(),
                                Value::String("identity".to_owned()),
                            );
                            hits.push(hit);
                        } else if let Some(q) = unary_var_app(b_tree)? {
                            if q.var == inner.var && q.signature != decoder_sig {
                                let mut sub = BTreeMap::new();
                                sub.insert("x".to_owned(), inner.var);
                                let mut hit = HitBuilder {
                                    r,
                                    binders,
                                    law: "reconstruction",
                                    operation: inner.head.clone(),
                                    subject: inner.head,
                                    direction: direction.to_owned(),
                                    substitution: sub,
                                    signature: inner.signature,
                                }
                                .build()?;
                                hit.decoder = Some(dec_head);
                                hit.readout = Some(q.head);
                                hit.extra.insert(
                                    "decoder_signature".to_owned(),
                                    Value::String(decoder_sig),
                                );
                                hit.extra.insert(
                                    "readout_signature".to_owned(),
                                    Value::String(q.signature),
                                );
                                hit.extra.insert(
                                    "recovered".to_owned(),
                                    Value::String("readout".to_owned()),
                                );
                                hits.push(hit);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(hits)
}

fn shift_vars(tree: &Value, amount: i64, depth: i64) -> Value {
    let Some(arr) = tree.as_array() else {
        return tree.clone();
    };
    if arr.is_empty() {
        return tree.clone();
    }
    let tag = arr[0].as_str().unwrap_or("");
    match tag {
        "v" if arr.len() >= 2 => {
            if let Some(idx) = arr[1].as_i64() {
                json!(["v", if idx >= depth { idx + amount } else { idx }])
            } else {
                tree.clone()
            }
        }
        "lam" | "pi" if arr.len() >= 4 => json!([
            tag,
            arr[1],
            shift_vars(&arr[2], amount, depth),
            shift_vars(&arr[3], amount, depth + 1)
        ]),
        "let" if arr.len() >= 5 => json!([
            "let",
            arr[1],
            shift_vars(&arr[2], amount, depth),
            shift_vars(&arr[3], amount, depth),
            shift_vars(&arr[4], amount, depth + 1)
        ]),
        "@" if arr.len() >= 3 => json!([
            "@",
            shift_vars(&arr[1], amount, depth),
            shift_vars(&arr[2], amount, depth)
        ]),
        "proj" if arr.len() >= 4 => {
            json!(["proj", arr[1], arr[2], shift_vars(&arr[3], amount, depth)])
        }
        _ => tree.clone(),
    }
}

fn descent_laws(
    r: &DetectRecord,
    binders: &[Binder],
    conclusion: &Value,
) -> Result<Vec<LawHitDto>, EngineError> {
    let Some((_ty, lhs, rhs)) = eq_parts(conclusion) else {
        return Ok(Vec::new());
    };
    let mut hits = Vec::new();
    for b in binders {
        let Some((_hty, hl, hr)) = eq_parts(&b.domain) else {
            continue;
        };
        let (Some(hx), Some(hy)) = (unary_var_app(hl)?, unary_var_app(hr)?) else {
            continue;
        };
        if hx.signature != hy.signature || hx.var == hy.var {
            continue;
        }
        let shift = (binders.len() - b.position) as i64;
        let x = hx.var + shift;
        let y = hy.var + shift;
        let n_signature = tree_key(&shift_vars(&hx.func, shift, 0))?;
        for (a_tree, b_tree, var) in [(lhs, rhs, (x, y)), (rhs, lhs, (y, x))] {
            let ua = match a_tree.as_array() {
                Some(a) if a.first().and_then(Value::as_str) == Some("@") && a.len() >= 3 => {
                    if tree_key(&a[1])? != n_signature {
                        continue;
                    }
                    unary_var_app(&a[2])?
                }
                _ => continue,
            };
            let ub = match b_tree.as_array() {
                Some(b_arr)
                    if b_arr.first().and_then(Value::as_str) == Some("@") && b_arr.len() >= 3 =>
                {
                    if tree_key(&b_arr[1])? != n_signature {
                        continue;
                    }
                    unary_var_app(&b_arr[2])?
                }
                _ => continue,
            };
            let (Some(ua), Some(ub)) = (ua, ub) else {
                continue;
            };
            if ua.signature != ub.signature || (ua.var, ub.var) != var {
                continue;
            }
            let mut sub = BTreeMap::new();
            sub.insert("x".to_owned(), x);
            sub.insert("y".to_owned(), y);
            let mut hit = HitBuilder {
                r,
                binders,
                law: "transformation_descent",
                operation: hx.head.clone(),
                subject: hx.head,
                direction: "implication_forward".to_owned(),
                substitution: sub,
                signature: n_signature.clone(),
            }
            .build()?;
            hit.transformation = Some(ua.head);
            hit.extra
                .insert("hypothesis_binder".to_owned(), json!(b.position));
            hit.extra.insert(
                "transformation_signature".to_owned(),
                Value::String(ua.signature),
            );
            hits.push(hit);
            break;
        }
    }
    Ok(hits)
}

#[derive(Clone)]
struct RepStep<'a> {
    operation: String,
    signature: String,
    relation: String,
    relation_signature: String,
    var: i64,
    record: &'a DetectRecord,
    binders: Vec<Binder>,
}

fn representative_step<'a>(
    r: &'a DetectRecord,
    binders: &[Binder],
    conclusion: &Value,
) -> Result<Vec<RepStep<'a>>, EngineError> {
    let mut steps = Vec::new();
    if let Some((_ty, lhs, rhs)) = eq_parts(conclusion) {
        if let Some(l_arr) = lhs.as_array() {
            if l_arr.first().and_then(Value::as_str) == Some("v") && l_arr.len() >= 2 {
                if let Some(lv) = l_arr[1].as_i64() {
                    if let Some(u) = unary_var_app(rhs)? {
                        if u.var == lv {
                            steps.push(RepStep {
                                operation: u.head,
                                signature: u.signature,
                                relation: "Eq".to_owned(),
                                relation_signature: tree_key(&json!(["c", name_tree("Eq"), []]))?,
                                var: lv,
                                record: r,
                                binders: binders.to_vec(),
                            });
                        }
                    }
                }
            }
        }
        return Ok(steps);
    }
    let (head, args) = app_decomp(conclusion);
    let head_name_ = match head.as_array() {
        Some(h) if h.first().and_then(Value::as_str) == Some("c") && h.len() >= 2 => {
            tree_name(&h[1])
        }
        _ => String::new(),
    };
    if head_name_.is_empty() || is_logical_head(leaf_of(&head_name_)) {
        return Ok(steps);
    }
    if args.len() >= 2 {
        if let Some(a2) = args[args.len() - 2].as_array() {
            if a2.first().and_then(Value::as_str) == Some("v") && a2.len() >= 2 {
                if let Some(lv) = a2[1].as_i64() {
                    if let Some(u) = unary_var_app(args[args.len() - 1])? {
                        if u.var == lv {
                            let mut sig_tree = head.clone();
                            for p in &args[..args.len() - 2] {
                                sig_tree = json!(["@", sig_tree, p]);
                            }
                            steps.push(RepStep {
                                operation: u.head,
                                signature: u.signature,
                                relation: head_name_,
                                relation_signature: tree_key(&sig_tree)?,
                                var: lv,
                                record: r,
                                binders: binders.to_vec(),
                            });
                        }
                    }
                }
            }
        }
    }
    Ok(steps)
}

fn step_joins_classifier(clf: &LawHitDto, step: &RepStep<'_>) -> bool {
    clf.subject_operation == step.operation
        && clf.substitution_signature == step.signature
        && clf.extra.get("relation_shape").and_then(Value::as_str) == Some("binary_xy")
        && clf.relation.as_deref() == Some(step.relation.as_str())
        && clf.relation_signature.as_deref() == Some(step.relation_signature.as_str())
}

fn representative_hit(
    clf: &LawHitDto,
    step: &RepStep<'_>,
    evidence: Vec<String>,
    direction: String,
) -> Result<LawHitDto, EngineError> {
    let mut sub = BTreeMap::new();
    sub.insert("x".to_owned(), step.var);
    let mut hit = HitBuilder {
        r: step.record,
        binders: &step.binders,
        law: "representative",
        operation: step.operation.clone(),
        subject: step.operation.clone(),
        direction,
        substitution: sub,
        signature: step.signature.clone(),
    }
    .build()?;
    hit.relation = Some(step.relation.clone());
    hit.relation_signature = Some(step.relation_signature.clone());
    hit.evidence = evidence;
    hit.extra.insert(
        "classifier_theorem".to_owned(),
        Value::String(clf.theorem.clone()),
    );
    hit.extra.insert(
        "classifier_direction".to_owned(),
        Value::String(clf.direction.clone()),
    );
    hit.extra.insert(
        "classifier_universe_count".to_owned(),
        json!(clf.universe_count),
    );
    hit.extra.insert(
        "step_theorem".to_owned(),
        Value::String(step.record.name.clone()),
    );
    Ok(hit)
}

fn and_representative(
    r: &DetectRecord,
    binders: &[Binder],
    conclusion: &Value,
) -> Result<Vec<LawHitDto>, EngineError> {
    let Some((p0, p1)) = and_parts(conclusion) else {
        return Ok(Vec::new());
    };
    let parts = [p0, p1];
    let mut hits = Vec::new();
    for i in 0..2 {
        let Some((s0, s1)) = iff_parts(parts[i]) else {
            continue;
        };
        let classifiers = classifier_from_iff(r, binders, [s0, s1], "and_iff")?;
        let steps = representative_step(r, binders, parts[1 - i])?;
        for clf in &classifiers {
            for step in &steps {
                if step_joins_classifier(clf, step) {
                    hits.push(representative_hit(
                        clf,
                        step,
                        vec![r.name.clone()],
                        format!("and_classifier_{}", if i == 0 { "left" } else { "right" }),
                    )?);
                }
            }
        }
    }
    Ok(hits)
}

pub fn detect_laws(records: &[DetectRecord]) -> Result<Vec<LawHitDto>, EngineError> {
    let mut hits: Vec<LawHitDto> = Vec::new();
    let mut steps: Vec<RepStep<'_>> = Vec::new();
    for r in records {
        if !matches!(r.kind.as_str(), "theorem" | "thm") {
            continue;
        }
        if r.type_tree.is_null() || has_invalid(&r.type_tree) {
            continue;
        }
        let (binders, conclusion) = telescope(&r.type_tree);
        if let Some((s0, s1)) = iff_parts(conclusion) {
            hits.extend(classifier_from_iff(r, &binders, [s0, s1], "iff")?);
            hits.extend(certificate_from_iff(r, &binders, [s0, s1])?);
        }
        if and_parts(conclusion).is_some() {
            hits.extend(and_representative(r, &binders, conclusion)?);
        }
        if let Some((_ty, lhs, rhs)) = eq_parts(conclusion) {
            hits.extend(eq_laws(r, &binders, lhs, rhs)?);
            hits.extend(descent_laws(r, &binders, conclusion)?);
        }
        steps.extend(representative_step(r, &binders, conclusion)?);
    }

    let classifiers: Vec<LawHitDto> = hits
        .iter()
        .filter(|h| h.law == "classification")
        .cloned()
        .collect();
    for clf in &classifiers {
        for step in &steps {
            if step.record.name == clf.theorem {
                continue;
            }
            if step_joins_classifier(clf, step) {
                hits.push(representative_hit(
                    clf,
                    step,
                    vec![clf.theorem.clone(), step.record.name.clone()],
                    "joined_classifier_step".to_owned(),
                )?);
            }
        }
    }

    let mut seen: HashSet<String> = HashSet::new();
    let mut unique = Vec::new();
    for h in hits {
        let dedupe_key = tree_key(&json!([
            h.law,
            h.operation,
            h.subject_operation,
            h.theorem,
            h.direction,
            h.substitution_signature,
            h.parameter_substitution,
            h.relation,
            h.evidence
        ]))?;
        if seen.insert(dedupe_key) {
            unique.push(h);
        }
    }
    unique.sort_by(|a, b| {
        a.law
            .cmp(&b.law)
            .then_with(|| a.subject_operation.cmp(&b.subject_operation))
            .then_with(|| a.theorem.cmp(&b.theorem))
            .then_with(|| a.direction.cmp(&b.direction))
    });
    Ok(unique)
}

#[derive(Clone, Debug, Serialize)]
pub struct JoinedProfileDto {
    pub join_key: (String, String),
    pub operation: String,
    pub substitution_signature: String,
    pub laws: Vec<String>,
    pub relations: Vec<String>,
    pub theorems: Vec<String>,
    pub hits: Vec<LawHitDto>,
    pub confidence: String,
}

fn joined_profiles(hits: &[LawHitDto]) -> Vec<JoinedProfileDto> {
    let mut groups: BTreeMap<(String, String), Vec<LawHitDto>> = BTreeMap::new();
    for h in hits {
        let k = (
            h.join_key_pair().0.to_owned(),
            h.join_key_pair().1.to_owned(),
        );
        groups.entry(k).or_default().push(h.clone());
    }
    let mut out = Vec::with_capacity(groups.len());
    for (key, mut hs) in groups {
        hs.sort_by(|a, b| a.law.cmp(&b.law).then_with(|| a.theorem.cmp(&b.theorem)));
        let laws: BTreeSet<String> = hs.iter().map(|h| h.law.clone()).collect();
        let relations: BTreeSet<String> = hs.iter().filter_map(|h| h.relation.clone()).collect();
        let theorems: BTreeSet<String> = hs.iter().map(|h| h.theorem.clone()).collect();
        out.push(JoinedProfileDto {
            operation: key.0.clone(),
            substitution_signature: key.1.clone(),
            join_key: key,
            laws: laws.into_iter().collect(),
            relations: relations.into_iter().collect(),
            theorems: theorems.into_iter().collect(),
            hits: hs,
            confidence: CONFIDENCE.to_owned(),
        });
    }
    out
}

#[derive(Clone, Debug, Serialize)]
pub struct DetectCliPayload {
    pub records: usize,
    pub candidate_pairs: Vec<CandidatePairDto>,
    pub buckets: Vec<BucketStatsDto>,
    pub total_pairs: usize,
    pub emitted_pairs: usize,
    pub omitted_pairs: usize,
    pub incomplete: bool,
    pub eligible_pairs: usize,
    pub visited_pairs: usize,
    pub generated_candidates: usize,
    pub duplicate_candidates: usize,
    pub verified_pairs: usize,
    pub scores_evaluated: usize,
    pub postings_visited: usize,
    pub incomplete_recall: bool,
    pub omitted_establishes_inequivalence: bool,
    pub retrieval: String,
    pub law_hits: Vec<LawHitDto>,
    pub law_counts: BTreeMap<String, usize>,
    pub pilot_role_counts: BTreeMap<String, usize>,
    pub joined_profiles: Vec<JoinedProfileDto>,
    pub subterm_pairs: Vec<SubtermPairDto>,
    pub confidence: String,
    pub authority_effect: String,
}

pub fn detect_cli_payload(
    records: &[DetectRecord],
    mode: &str,
    max_pairs_per_bucket: Option<usize>,
    aliases: Option<&AliasWhitelist>,
    max_rare_df: usize,
    max_scores: Option<usize>,
    max_postings: Option<usize>,
) -> Result<DetectCliPayload, EngineError> {
    let bucket = bucket_pairs(
        records,
        mode,
        max_pairs_per_bucket,
        aliases,
        max_rare_df,
        max_scores,
        max_postings,
    )?;
    let hits = detect_laws(records)?;
    let mut law_counts_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut pilot_role_map: BTreeMap<String, usize> = BTreeMap::new();
    for h in &hits {
        *law_counts_map.entry(h.law.clone()).or_insert(0) += 1;
        if let Some(ref role) = h.pilot_role {
            *pilot_role_map.entry(role.clone()).or_insert(0) += 1;
        }
    }
    let profiles = joined_profiles(&hits);
    let subterms = subterm_candidate_pairs(records, max_rare_df, true, None, None)?;

    Ok(DetectCliPayload {
        records: records.len(),
        candidate_pairs: bucket.pairs.iter().map(CandidateInternal::to_dto).collect(),
        buckets: bucket.buckets.into_iter().map(|b| b.dto).collect(),
        total_pairs: bucket.total_pairs,
        emitted_pairs: bucket.emitted_pairs,
        omitted_pairs: bucket.omitted_pairs,
        incomplete: bucket.incomplete,
        eligible_pairs: bucket.eligible_pairs,
        visited_pairs: bucket.visited_pairs,
        generated_candidates: bucket.generated_candidates,
        duplicate_candidates: bucket.duplicate_candidates,
        verified_pairs: bucket.verified_pairs,
        scores_evaluated: bucket.scores_evaluated,
        postings_visited: bucket.postings_visited,
        incomplete_recall: bucket.incomplete_recall,
        omitted_establishes_inequivalence: bucket.omitted_establishes_inequivalence,
        retrieval: bucket.retrieval,
        law_hits: hits,
        law_counts: law_counts_map,
        pilot_role_counts: pilot_role_map,
        joined_profiles: profiles,
        subterm_pairs: subterms,
        confidence: CONFIDENCE.to_owned(),
        authority_effect: "None".to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(name: &str) -> Value {
        json!(["c", name_tree(name), []])
    }

    fn app2(f: Value, a: Value, b: Value) -> Value {
        json!(["@", ["@", f, a], b])
    }

    fn pi(dom: Value, body: Value) -> Value {
        json!(["pi", 0, dom, body])
    }

    #[test]
    fn exact_rational_formats_like_python_fraction() {
        let a = ExactRational::new(1, 2).unwrap();
        let b = ExactRational::new(1, 3).unwrap();
        let sum = a.checked_add(b).unwrap();
        assert_eq!(sum.to_string(), "5/6");
        let whole = ExactRational::new(2, 4).unwrap().checked_add(a).unwrap();
        assert_eq!(whole.to_string(), "1");
        assert!(sum < whole);
    }

    #[test]
    fn detect_laws_and_cross_bucket_pairs_match_expected_shapes() {
        let x = c("X");
        let clf = DetectRecord {
            file: "out/Aleph/F.lean".to_owned(),
            name: "A.N_classifies".to_owned(),
            kind: "theorem".to_owned(),
            universe_count: 0,
            type_tree: pi(
                x.clone(),
                pi(
                    x.clone(),
                    app2(
                        c("Iff"),
                        json!([
                            "@",
                            ["@", ["@", c("Eq"), x.clone()], ["@", c("A.N"), ["v", 1]]],
                            ["@", c("A.N"), ["v", 0]]
                        ]),
                        app2(c("A.E"), json!(["v", 1]), json!(["v", 0])),
                    ),
                ),
            ),
            body: None,
            group: None,
            module: String::new(),
        };
        let step = DetectRecord {
            file: "out/Aleph/F.lean".to_owned(),
            name: "A.E_N".to_owned(),
            kind: "theorem".to_owned(),
            universe_count: 0,
            type_tree: pi(
                x.clone(),
                app2(c("A.E"), json!(["v", 0]), json!(["@", c("A.N"), ["v", 0]])),
            ),
            body: None,
            group: None,
            module: String::new(),
        };
        let def_a = DetectRecord {
            file: "out/Aleph/F.lean".to_owned(),
            name: "Aleph.f".to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: pi(x.clone(), x.clone()),
            body: Some(json!(["lam", 0, x.clone(), ["v", 0]])),
            group: None,
            module: String::new(),
        };
        let def_b = DetectRecord {
            file: "out/Math/G.lean".to_owned(),
            name: "Math.g".to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: pi(x.clone(), x.clone()),
            body: Some(json!(["lam", 0, x, ["v", 0]])),
            group: None,
            module: String::new(),
        };
        let payload = detect_cli_payload(
            &[clf, step, def_a, def_b],
            "cross",
            None,
            None,
            4,
            None,
            None,
        )
        .unwrap();
        assert_eq!(payload.total_pairs, 1);
        assert!(!payload.omitted_establishes_inequivalence);
        assert_eq!(payload.law_counts.get("classification"), Some(&1));
        assert_eq!(payload.law_counts.get("representative"), Some(&1));
        assert_eq!(payload.pilot_role_counts.get("classifier"), Some(&1));
    }
}

#[cfg(test)]
mod phase03_domain_tests {
    use super::*;

    fn c(name: &str) -> Value {
        json!(["c", name_tree(name), []])
    }

    fn rat(n: i128, d: i128) -> ExactRational {
        ExactRational::new(n, d).unwrap()
    }

    // E1: denominators > 2^64 whose f64 images coincide must still order exactly.
    #[test]
    fn e1_exact_rational_cmp_is_exact_beyond_i128_cross_products() {
        let n: i128 = 1i128 << 70;
        let a = rat(n, n + 1);
        let b = rat(n + 1, n + 2);
        let d = rat(n + 2, n + 3);
        assert_eq!(
            (a.num as f64) / (a.den as f64),
            (b.num as f64) / (b.den as f64)
        );
        assert_ne!(a, b);
        assert_eq!(a.cmp(&b), std::cmp::Ordering::Less);
        assert_eq!(b.cmp(&a), std::cmp::Ordering::Greater);
        assert_eq!(b.cmp(&d), std::cmp::Ordering::Less);
        assert_eq!(a.cmp(&d), std::cmp::Ordering::Less);
        let a2 = rat(n * 3, (n + 1) * 3);
        assert_eq!(a, a2);
        assert_eq!(a.cmp(&a2), std::cmp::Ordering::Equal);
        let na = rat(-n, n + 1);
        let nb = rat(-(n + 1), n + 2);
        assert_eq!(na.cmp(&nb), std::cmp::Ordering::Greater);
        assert_eq!(nb.cmp(&na), std::cmp::Ordering::Less);
        assert_eq!(na.cmp(&a), std::cmp::Ordering::Less);
        let big = rat(i128::MAX, 1);
        let tiny = rat(1, i128::MAX);
        let min = rat(-i128::MAX, 1);
        assert_eq!(big.cmp(&tiny), std::cmp::Ordering::Greater);
        assert_eq!(min.cmp(&tiny), std::cmp::Ordering::Less);
        assert_eq!(
            rat(i128::MAX, i128::MAX - 1).cmp(&rat(i128::MAX - 1, i128::MAX - 2)),
            std::cmp::Ordering::Less
        );
        let all = [a, b, d, a2, na, nb, big, tiny, min, ExactRational::zero()];
        for x in &all {
            for y in &all {
                assert_eq!(x.cmp(y) == std::cmp::Ordering::Equal, x == y, "{x} vs {y}");
                assert_eq!(x.cmp(y), y.cmp(x).reverse(), "{x} vs {y}");
                for z in &all {
                    if x <= y && y <= z {
                        assert!(x <= z, "{x} <= {y} <= {z}");
                    }
                }
            }
        }
    }

    // E2: every emitted subterm norm is the subterm normalized at its own root.
    #[test]
    fn e2_normalized_subterms_use_local_de_bruijn_depth() {
        let x = c("X");
        let f = c("F");
        let tree = json!(["lam", 0, x, ["@", f, ["v", 0]]]);
        let mut out = Vec::new();
        let (whole, size) = normalized_subterms_fast(&tree, &mut out);
        assert_eq!(whole, tree);
        assert_eq!(size, 5);
        let norms: Vec<Value> = out.iter().map(|(n, _)| n.clone()).collect();
        assert!(norms.contains(&json!(["@", f, ["v_free", 0]])), "{norms:?}");
        assert!(norms.contains(&json!(["v_free", 0])), "{norms:?}");
        assert!(!norms.contains(&json!(["@", f, ["v", 0]])), "{norms:?}");
        assert!(norms.contains(&tree));

        // Nested binders: inner lam keeps its own v0 bound, outer var becomes free.
        let nested = json!(["lam", 0, x, ["lam", 0, x, ["@", ["v", 0], ["v", 1]]]]);
        let mut out2 = Vec::new();
        let (whole2, _) = normalized_subterms_fast(&nested, &mut out2);
        assert_eq!(whole2, nested);
        let norms2: Vec<Value> = out2.iter().map(|(n, _)| n.clone()).collect();
        assert!(
            norms2.contains(&json!(["lam", 0, x, ["@", ["v", 0], ["v_free", 0]]])),
            "{norms2:?}"
        );
        assert!(
            norms2.contains(&json!(["@", ["v_free", 0], ["v_free", 1]])),
            "{norms2:?}"
        );

        // let body binds one variable.
        let lt = json!(["let", 0, x, f, ["@", ["v", 0], ["v", 1]]]);
        let mut out3 = Vec::new();
        let (whole3, _) = normalized_subterms_fast(&lt, &mut out3);
        assert_eq!(
            whole3,
            json!(["let", 0, x, f, ["@", ["v", 0], ["v_free", 0]]])
        );

        // The same loose subterm at different depths gets one norm; a closed
        // subterm with the same body text gets a different one.
        let loose_top = json!(["@", f, ["v", 0]]);
        let mut o4 = Vec::new();
        let (n_top, _) = normalized_subterms_fast(&loose_top, &mut o4);
        let inner = out.iter().find(|(_, s)| *s == 3).unwrap().0.clone();
        assert_eq!(n_top, inner);
        assert_ne!(n_top, whole);
    }

    // E4: metadata positions are not walked; levels survive tree targets.
    #[test]
    fn e4_expand_aliases_walks_only_expression_children_and_keeps_levels() {
        let mut wl = AliasWhitelist {
            mapping: BTreeMap::new(),
            max_expansions: 32,
        };
        wl.mapping
            .insert("A.alias".to_owned(), json!(["c", name_tree("A.real"), []]));
        let lv = json!([["param", "u"]]);
        let occ = json!(["c", name_tree("A.alias"), lv]);
        let out = expand_aliases(Some(&occ), &wl, None).unwrap();
        assert_eq!(out.expanded, Some(json!(["c", name_tree("A.real"), lv])));

        let meta = json!(["sort", ["c", name_tree("A.alias"), []]]);
        let out = expand_aliases(Some(&meta), &wl, None).unwrap();
        assert_eq!(out.expanded, Some(meta.clone()));
        assert_eq!(out.count, 0);
        let binder_meta = json!(["lam", ["c", name_tree("A.alias"), []], c("X"), ["v", 0]]);
        let out = expand_aliases(Some(&binder_meta), &wl, None).unwrap();
        assert_eq!(out.expanded, Some(binder_meta.clone()));
        assert_eq!(out.count, 0);
    }

    #[test]
    fn e4_expand_aliases_level_conflicts_fail_closed() {
        let lv = json!([["param", "u"]]);
        let other = json!([["zero"]]);
        let occ = json!(["c", name_tree("A.alias"), lv]);
        let mut wl = AliasWhitelist {
            mapping: BTreeMap::new(),
            max_expansions: 32,
        };
        wl.mapping.insert(
            "A.alias".to_owned(),
            json!(["@", ["c", name_tree("A.real"), []], c("K")]),
        );
        let out = expand_aliases(Some(&occ), &wl, None).unwrap();
        assert_eq!(
            out.expanded,
            Some(json!(["@", ["c", name_tree("A.real"), lv], c("K")]))
        );
        wl.mapping
            .insert("A.alias".to_owned(), json!(["c", name_tree("A.real"), lv]));
        let same = expand_aliases(Some(&occ), &wl, None).unwrap();
        assert_eq!(same.expanded, Some(json!(["c", name_tree("A.real"), lv])));
        wl.mapping.insert(
            "A.alias".to_owned(),
            json!(["c", name_tree("A.real"), other]),
        );
        let err = expand_aliases(Some(&occ), &wl, None).unwrap_err();
        assert_eq!(err.code, "alias-level-conflict");
        wl.mapping
            .insert("A.alias".to_owned(), json!(["lam", 0, c("X"), ["v", 0]]));
        let err = expand_aliases(Some(&occ), &wl, None).unwrap_err();
        assert_eq!(err.code, "alias-level-loss");
        let bare = json!(["c", name_tree("A.alias"), []]);
        assert!(expand_aliases(Some(&bare), &wl, None).is_ok());
    }

    // E5: variables bound inside a domain are not dependence on earlier binders.
    #[test]
    fn e5_contains_var_counts_only_loose_variables() {
        let nat = c("Nat");
        let eq = |a: Value, b: Value| json!(["@", ["@", ["@", c("Eq"), nat.clone()], a], b]);
        let closed = json!(["pi", 0, nat, eq(json!(["v", 0]), json!(["v", 0]))]);
        assert!(!contains_var(&closed));
        let open = json!(["pi", 0, nat, eq(json!(["v", 0]), json!(["v", 1]))]);
        assert!(contains_var(&open));
        assert!(contains_var(&json!(["v", 0])));
        let let_closed = json!(["let", 0, nat, c("Nat.zero"), ["v", 0]]);
        assert!(!contains_var(&let_closed));
        let let_open = json!(["let", 0, nat, ["v", 0], ["v", 0]]);
        assert!(contains_var(&let_open));
        let binders = vec![Binder {
            position: 0,
            binder_kind: json!(0),
            domain: closed,
        }];
        let (hyps, restrictions) = binder_summary(&binders).unwrap();
        assert_eq!(hyps[0].classification, "value_or_hypothesis");
        assert!(restrictions.is_empty());
    }

    fn def(file: &str, name: &str, body: Value) -> DetectRecord {
        let x = c("X");
        DetectRecord {
            file: file.to_owned(),
            name: name.to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: json!(["pi", 0, x, x]),
            body: Some(body),
            group: None,
            module: String::new(),
        }
    }

    // E3: alias-expanded bodies drive same-body postings and rare subterms.
    #[test]
    fn e3_alias_expansion_participates_in_indexed_bucketing() {
        let x = c("X");
        let recs = vec![
            def(
                "out/Aleph/F.lean",
                "Aleph.f",
                json!(["lam", 0, x, ["@", ["@", c("A.alias"), c("K")], ["v", 0]]]),
            ),
            def(
                "out/Math/G.lean",
                "Math.g",
                json!(["lam", 0, x, ["@", ["@", c("A.real"), c("K")], ["v", 0]]]),
            ),
            def(
                "out/Math/A.lean",
                "Math.a",
                json!(["lam", 0, x, ["@", ["@", c("B.other"), c("J")], ["v", 0]]]),
            ),
        ];
        let mut wl = AliasWhitelist {
            mapping: BTreeMap::new(),
            max_expansions: 32,
        };
        wl.mapping.insert("A.alias".to_owned(), json!("A.real"));
        let res = bucket_pairs(&recs, "cross", Some(1), Some(&wl), 4, None, None).unwrap();
        assert_eq!(res.pairs.len(), 1);
        let p = &res.pairs[0];
        assert_eq!(
            (p.left.name.as_str(), p.right.name.as_str()),
            ("Aleph.f", "Math.g")
        );
        assert!(p.same_body_after_alias);
        assert!(!p.shared_rare_subterms.is_empty());
    }
}
