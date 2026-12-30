//! Finite demand-preservation, obstruction witness generation, coarsest stable
//! partition refinement, and omega compression (`obstruction.py`, `refine.py`,
//! `lift_forget.py`, `omega_compress.py` port).
//!
//! AuthorityEffect: None. Every check quantifies over the supplied finite
//! carrier only; `uniqueness_claimed` is always `false`.

use crate::domain::expr::canonical_json;
use crate::outcome::EngineError;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

pub const COMPRESSION_RECEIPT_SCHEMA: &str = "aleph_ir.use_cases.omega_compression_receipt/v1";

fn default_true() -> bool {
    true
}

fn default_reject() -> String {
    "reject".to_owned()
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CompressInput {
    pub carrier: Vec<Value>,
    pub report: Value,
    #[serde(default)]
    pub demands: BTreeMap<String, Value>,
    #[serde(default)]
    pub transitions: Option<BTreeMap<String, Value>>,
    #[serde(default = "default_true")]
    pub allow_repair: bool,
    #[serde(default)]
    pub cost_budget: Option<f64>,
    #[serde(default = "default_reject")]
    pub missing_policy: String,
}

#[derive(Clone, PartialEq, Debug, Serialize, Deserialize)]
pub struct CompressionReceipt {
    pub schema: String,
    pub authority_effect: String,
    pub outcome: String,
    pub demand_names: Vec<String>,
    pub transition_names: Vec<String>,
    pub retained_classes: usize,
    pub forgotten_pairs: usize,
    pub carrier_size: usize,
    pub recoverable_demands: Vec<String>,
    pub unrecoverable_demands: Vec<String>,
    pub witness: Option<Value>,
    pub residual_tags: Option<BTreeMap<String, usize>>,
    /// Exact class growth of the repair (integer; never a float).
    pub repair_cost: Option<u64>,
    pub cost_budget: Option<f64>,
    pub uniqueness_claimed: bool,
    pub native_lean_cross_check: Option<Value>,
    pub notes: Vec<String>,
}

/// Exact `cost > budget` for an integer cost and a finite budget: a negative
/// budget is exceeded by every cost, otherwise `cost > floor(budget)`.
/// Non-finite budgets are refused before this point; treated as exceeded here.
pub fn cost_exceeds_budget(cost: u64, budget: f64) -> bool {
    if !budget.is_finite() || budget < 0.0 {
        return true;
    }
    // 2^64 as f64 is exact; every finite budget at or above it admits all u64 costs.
    if budget >= 18_446_744_073_709_551_616.0 {
        return false;
    }
    cost > budget.floor() as u64
}

fn elem_key(v: &Value) -> Result<String, EngineError> {
    canonical_json(v)
}

fn elem_str_key(v: &Value) -> Result<String, EngineError> {
    match v {
        Value::String(s) => Ok(s.clone()),
        other => canonical_json(other),
    }
}

fn parse_table(
    carrier: &[Value],
    carrier_keys: &[String],
    raw: &Value,
    what: &str,
) -> Result<Vec<Value>, String> {
    if let Some(obj) = raw.as_object() {
        let mut expected_map: HashMap<String, usize> = HashMap::new();
        for (i, elem) in carrier.iter().enumerate() {
            let sk = elem_str_key(elem).map_err(|e| e.detail)?;
            expected_map.insert(sk, i);
        }
        for k in obj.keys() {
            if !expected_map.contains_key(k) {
                return Err(format!("{what} has keys outside the carrier: {k:?}"));
            }
        }
        let mut out = Vec::with_capacity(carrier.len());
        for elem in carrier {
            let sk = elem_str_key(elem).map_err(|e| e.detail)?;
            let Some(val) = obj.get(&sk) else {
                return Err(format!("{what} is partial; missing {elem}"));
            };
            out.push(val.clone());
        }
        return Ok(out);
    }
    if let Some(arr) = raw.as_array() {
        let mut by_key: HashMap<String, Value> = HashMap::new();
        let carrier_set: HashSet<&str> = carrier_keys.iter().map(String::as_str).collect();
        for pair in arr {
            let Some(items) = pair.as_array().filter(|p| p.len() == 2) else {
                return Err(format!("{what} array entries must be [key, value] pairs"));
            };
            let k = elem_key(&items[0]).map_err(|e| e.detail)?;
            if !carrier_set.contains(k.as_str()) {
                return Err(format!("{what} has keys outside the carrier: {}", items[0]));
            }
            by_key.insert(k, items[1].clone());
        }
        let mut out = Vec::with_capacity(carrier.len());
        for (idx, ck) in carrier_keys.iter().enumerate() {
            let Some(val) = by_key.get(ck) else {
                return Err(format!("{what} is partial; missing {}", carrier[idx]));
            };
            out.push(val.clone());
        }
        return Ok(out);
    }
    Err(format!(
        "{what} must be a JSON object or [key, value] pair array"
    ))
}

fn parse_transition_table(
    carrier: &[Value],
    carrier_keys: &[String],
    raw: &Value,
    name: &str,
    missing_policy: &str,
) -> Result<(Vec<usize>, usize), String> {
    let mut index_of: HashMap<&str, usize> = HashMap::new();
    for (i, ck) in carrier_keys.iter().enumerate() {
        index_of.insert(ck.as_str(), i);
    }
    let mut raw_imgs: Vec<Option<Value>> = Vec::with_capacity(carrier.len());
    if let Some(obj) = raw.as_object() {
        let mut str_to_idx: HashMap<String, usize> = HashMap::new();
        for (i, elem) in carrier.iter().enumerate() {
            let sk = elem_str_key(elem).map_err(|e| e.detail)?;
            str_to_idx.insert(sk, i);
        }
        for k in obj.keys() {
            if !str_to_idx.contains_key(k) {
                return Err(format!(
                    "transition {name:?} has keys outside the carrier: {k:?}"
                ));
            }
        }
        for elem in carrier {
            let sk = elem_str_key(elem).map_err(|e| e.detail)?;
            raw_imgs.push(obj.get(&sk).cloned());
        }
    } else if let Some(arr) = raw.as_array() {
        let mut by_key: HashMap<String, Value> = HashMap::new();
        for pair in arr {
            let Some(items) = pair.as_array().filter(|p| p.len() == 2) else {
                return Err(format!(
                    "transition {name:?} array entries must be [key, value] pairs"
                ));
            };
            let k = elem_key(&items[0]).map_err(|e| e.detail)?;
            if !index_of.contains_key(k.as_str()) {
                return Err(format!(
                    "transition {name:?} has keys outside the carrier: {}",
                    items[0]
                ));
            }
            by_key.insert(k, items[1].clone());
        }
        for ck in carrier_keys {
            raw_imgs.push(by_key.get(ck).cloned());
        }
    } else {
        return Err(format!(
            "transition {name:?} must be a JSON object or [key, value] pair array"
        ));
    }

    let mut table = Vec::with_capacity(carrier.len());
    let mut filled = 0usize;
    for (i, opt_img) in raw_imgs.into_iter().enumerate() {
        let is_missing = matches!(&opt_img, None | Some(Value::Null));
        if is_missing {
            if missing_policy == "self_loop" {
                table.push(i);
                filled += 1;
                continue;
            }
            return Err(format!(
                "transition {name:?} is partial (no image for {})",
                carrier[i]
            ));
        }
        let Some(img) = opt_img else {
            return Err(format!(
                "transition {name:?} is partial (no image for {})",
                carrier[i]
            ));
        };
        let img_key = elem_key(&img).map_err(|e| e.detail)?;
        let Some(&target_idx) = index_of.get(img_key.as_str()) else {
            return Err(format!(
                "transition {name:?}({}) = {img} lies outside the carrier; the test set must be closed under transitions",
                carrier[i]
            ));
        };
        table.push(target_idx);
    }
    Ok((table, filled))
}

fn forgotten_pair_count(report: &[Value]) -> usize {
    let mut count = 0usize;
    for i in 0..report.len() {
        for j in (i + 1)..report.len() {
            if report[i] == report[j] {
                count += 1;
            }
        }
    }
    count
}

fn distinct_value_count(values: &[Value]) -> Result<usize, EngineError> {
    let mut set = HashSet::new();
    for v in values {
        set.insert(canonical_json(v)?);
    }
    Ok(set.len())
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct ObstructionCounterexample {
    pub demand_class: String,
    pub demand_name: String,
    pub witness: Value,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize)]
pub struct DemandStatus {
    pub demand_class: String,
    pub demand_name: String,
    pub obstructed: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct ObstructionResult {
    pub counterexamples: Vec<ObstructionCounterexample>,
    pub demands_checked: Vec<DemandStatus>,
}

pub fn find_obstructions_indexed(
    carrier: &[Value],
    report: &[Value],
    demands: &[(String, Vec<Value>)],
    transitions: &[(String, Vec<usize>)],
) -> Result<ObstructionResult, EngineError> {
    let mut merged_pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..carrier.len() {
        for j in (i + 1)..carrier.len() {
            if report[i] == report[j] {
                merged_pairs.push((i, j));
            }
        }
    }

    let mut found: HashMap<&'static str, ObstructionCounterexample> = HashMap::new();
    let mut demand_status: HashSet<(&'static str, String)> = HashSet::new();

    let mut record = |cls: &'static str, name: &str, witness: Value| {
        demand_status.insert((cls, name.to_owned()));
        found
            .entry(cls)
            .or_insert_with(|| ObstructionCounterexample {
                demand_class: cls.to_owned(),
                demand_name: name.to_owned(),
                witness,
            });
    };

    for (i, j) in merged_pairs {
        let x = &carrier[i];
        let y = &carrier[j];
        let rep = &report[i];
        for (name, q) in demands {
            if q[i] != q[j] {
                record(
                    "protected-observation",
                    name,
                    json!({
                        "x": x,
                        "y": y,
                        "report": rep,
                        "q_x": q[i],
                        "q_y": q[j],
                        "decoder_consequence": "no decoder d with d(N(x)) = q(x) on this carrier",
                    }),
                );
            }
        }
        for (name, t) in transitions {
            let ti = t[i];
            let tj = t[j];
            if report[ti] != report[tj] {
                record(
                    "transformation",
                    name,
                    json!({
                        "x": x,
                        "y": y,
                        "report": rep,
                        "T_x": carrier[ti],
                        "T_y": carrier[tj],
                        "report_T_x": report[ti],
                        "report_T_y": report[tj],
                    }),
                );
            }
        }
    }

    let mut declared: Vec<(&'static str, &str)> = Vec::new();
    for (name, _) in demands {
        declared.push(("protected-observation", name.as_str()));
    }
    for (name, _) in transitions {
        declared.push(("transformation", name.as_str()));
    }

    let demands_checked = declared
        .iter()
        .map(|&(cls, name)| DemandStatus {
            demand_class: cls.to_owned(),
            demand_name: name.to_owned(),
            obstructed: demand_status.contains(&(cls, name.to_owned())),
        })
        .collect();

    let mut ordered = Vec::new();
    let mut emitted_classes: HashSet<&'static str> = HashSet::new();
    for &(cls, _) in &declared {
        if emitted_classes.insert(cls) {
            if let Some(cx) = found.get(cls) {
                ordered.push(cx.clone());
            }
        }
    }

    Ok(ObstructionResult {
        counterexamples: ordered,
        demands_checked,
    })
}

#[derive(Clone, Debug)]
pub struct RefinementResult {
    pub partition: Vec<Vec<usize>>,
    pub initial_partition: Vec<Vec<usize>>,
    pub strict_passes: usize,
    pub total_passes: usize,
    pub bound: usize,
    pub splits: Vec<SplitRecord>,
    pub missing_filled: BTreeMap<String, usize>,
    pub stable: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct DistinguishingRecord {
    pub left_rep: Value,
    pub right_rep: Value,
    pub word: Vec<String>,
    pub left_successor: Value,
    pub right_successor: Value,
    pub left_initial_block: usize,
    pub right_initial_block: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct SplitRecord {
    pub pass: usize,
    pub parent_block: Vec<Value>,
    pub sub_blocks: Vec<Vec<Value>>,
    pub distinguishing: Vec<DistinguishingRecord>,
}

fn block_index_of(n: usize, partition: &[Vec<usize>]) -> Vec<usize> {
    let mut out = vec![0usize; n];
    for (b_id, block) in partition.iter().enumerate() {
        for &x in block {
            out[x] = b_id;
        }
    }
    out
}

pub fn is_stable_indexed(n: usize, partition: &[Vec<usize>], transitions: &[Vec<usize>]) -> bool {
    let index = block_index_of(n, partition);
    for table in transitions {
        for block in partition {
            if let Some(&first) = block.first() {
                let target = index[table[first]];
                if block.iter().any(|&x| index[table[x]] != target) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn refines_indexed(n: usize, finer: &[Vec<usize>], coarser: &[Vec<usize>]) -> bool {
    let coarse_index = block_index_of(n, coarser);
    for block in finer {
        if let Some(&first) = block.first() {
            let target = coarse_index[first];
            if block.iter().any(|&x| coarse_index[x] != target) {
                return false;
            }
        }
    }
    true
}

fn distinguishing_word_indexed(
    a: usize,
    b: usize,
    transition_names: &[String],
    transitions: &[Vec<usize>],
    initial_index: &[usize],
) -> Option<(Vec<String>, usize, usize)> {
    if initial_index[a] != initial_index[b] {
        return Some((Vec::new(), a, b));
    }
    let mut queue = VecDeque::new();
    let mut seen = HashSet::new();
    queue.push_back((a, b, Vec::new()));
    seen.insert((a, b));
    while let Some((p, q, word)) = queue.pop_front() {
        for (t_idx, name) in transition_names.iter().enumerate() {
            let pn = transitions[t_idx][p];
            let qn = transitions[t_idx][q];
            if initial_index[pn] != initial_index[qn] {
                let mut w = word;
                w.push(name.clone());
                return Some((w, pn, qn));
            }
            if seen.insert((pn, qn)) {
                let mut w = word.clone();
                w.push(name.clone());
                queue.push_back((pn, qn, w));
            }
        }
    }
    None
}

pub fn refine_partition_indexed(
    carrier: &[Value],
    readouts: &[Vec<Value>],
    transition_names: &[String],
    transitions: &[Vec<usize>],
    missing_filled: BTreeMap<String, usize>,
) -> Result<RefinementResult, EngineError> {
    let n = carrier.len();
    let mut partition: Vec<Vec<usize>> = Vec::new();
    let mut key_to_block: HashMap<String, usize> = HashMap::new();
    for x in 0..n {
        let mut tuple_vals = Vec::with_capacity(readouts.len());
        for tbl in readouts {
            tuple_vals.push(&tbl[x]);
        }
        let key = canonical_json(&Value::Array(tuple_vals.into_iter().cloned().collect()))?;
        if let Some(&b_id) = key_to_block.get(&key) {
            partition[b_id].push(x);
        } else {
            key_to_block.insert(key, partition.len());
            partition.push(vec![x]);
        }
    }

    let initial = partition.clone();
    let initial_index = block_index_of(n, &initial);
    let b0 = initial.len();
    let bound = n.saturating_sub(b0);

    let mut splits: Vec<SplitRecord> = Vec::new();
    let mut strict_passes = 0usize;
    let mut word_cache: HashMap<(usize, usize), (Vec<String>, usize, usize)> = HashMap::new();

    loop {
        let index = block_index_of(n, &partition);
        let mut groups: HashMap<Vec<usize>, usize> = HashMap::new();
        let mut new_partition: Vec<Vec<usize>> = Vec::new();
        for x in 0..n {
            let mut sig = Vec::with_capacity(1 + transitions.len());
            sig.push(index[x]);
            for table in transitions {
                sig.push(index[table[x]]);
            }
            if let Some(&gid) = groups.get(&sig) {
                new_partition[gid].push(x);
            } else {
                groups.insert(sig, new_partition.len());
                new_partition.push(vec![x]);
            }
        }
        if new_partition.len() == partition.len() {
            partition = new_partition;
            break;
        }
        strict_passes += 1;
        if strict_passes > bound {
            return Err(EngineError::new(
                "refinement-invariant",
                format!("strict passes {strict_passes} exceed |X|-b0 = {bound}"),
            ));
        }

        let new_index = block_index_of(n, &new_partition);
        for parent in &partition {
            let mut sub_blocks: Vec<&Vec<usize>> = Vec::new();
            let mut seen_blocks: HashSet<usize> = HashSet::new();
            for &x in parent {
                let nb = new_index[x];
                if seen_blocks.insert(nb) {
                    sub_blocks.push(&new_partition[nb]);
                }
            }
            if sub_blocks.len() < 2 {
                continue;
            }
            let mut distinguishing = Vec::new();
            let left_rep = sub_blocks[0][0];
            for sub in &sub_blocks[1..] {
                let right_rep = sub[0];
                let pair_key = (left_rep, right_rep);
                let found = if let Some(hit) = word_cache.get(&pair_key) {
                    hit.clone()
                } else {
                    let computed = distinguishing_word_indexed(
                        left_rep,
                        right_rep,
                        transition_names,
                        transitions,
                        &initial_index,
                    )
                    .ok_or_else(|| {
                        EngineError::new(
                            "refinement-invariant",
                            format!(
                                "split has no distinguishing word for {left_rep} vs {right_rep}"
                            ),
                        )
                    })?;
                    word_cache.insert(pair_key, computed.clone());
                    computed
                };
                let (word, left_succ, right_succ) = found;
                distinguishing.push(DistinguishingRecord {
                    left_rep: carrier[left_rep].clone(),
                    right_rep: carrier[right_rep].clone(),
                    word,
                    left_successor: carrier[left_succ].clone(),
                    right_successor: carrier[right_succ].clone(),
                    left_initial_block: initial_index[left_succ],
                    right_initial_block: initial_index[right_succ],
                });
            }
            splits.push(SplitRecord {
                pass: strict_passes,
                parent_block: parent.iter().map(|&i| carrier[i].clone()).collect(),
                sub_blocks: sub_blocks
                    .iter()
                    .map(|sb| sb.iter().map(|&i| carrier[i].clone()).collect())
                    .collect(),
                distinguishing,
            });
        }
        partition = new_partition;
    }

    let stable = is_stable_indexed(n, &partition, transitions);
    if !stable || !refines_indexed(n, &partition, &initial) {
        return Err(EngineError::new(
            "refinement-invariant",
            "refined partition failed stability or refinement post-check",
        ));
    }

    Ok(RefinementResult {
        partition,
        initial_partition: initial,
        strict_passes,
        total_passes: strict_passes + 1,
        bound,
        splits,
        missing_filled,
        stable,
    })
}

fn early_refusal(
    input: &CompressInput,
    demand_names: Vec<String>,
    transition_names: Vec<String>,
    witness: Value,
    note: String,
) -> CompressionReceipt {
    CompressionReceipt {
        schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
        authority_effect: "None".to_owned(),
        outcome: "REFUSED".to_owned(),
        demand_names,
        transition_names,
        retained_classes: 0,
        forgotten_pairs: 0,
        carrier_size: input.carrier.len(),
        recoverable_demands: Vec::new(),
        unrecoverable_demands: Vec::new(),
        witness: Some(witness),
        residual_tags: None,
        repair_cost: None,
        // A non-finite budget is not echoed (JSON cannot carry it).
        cost_budget: input.cost_budget.filter(|b| b.is_finite()),
        uniqueness_claimed: false,
        native_lean_cross_check: None,
        notes: vec![note],
    }
}

/// Finite demand-relative compression matching `omega_compress.py:compress_under_demand`.
pub fn compress_under_demand(input: &CompressInput) -> Result<CompressionReceipt, EngineError> {
    let demand_names: Vec<String> = input.demands.keys().cloned().collect();
    let transition_names: Vec<String> = input
        .transitions
        .as_ref()
        .map(|m| m.keys().cloned().collect())
        .unwrap_or_default();

    let mut carrier_keys = Vec::with_capacity(input.carrier.len());
    let mut seen = HashSet::new();
    for elem in &input.carrier {
        let key = elem_key(elem)?;
        if !seen.insert(key.clone()) {
            return Ok(CompressionReceipt {
                schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                authority_effect: "None".to_owned(),
                outcome: "REFUSED".to_owned(),
                demand_names,
                transition_names,
                retained_classes: 0,
                forgotten_pairs: 0,
                carrier_size: input.carrier.len(),
                recoverable_demands: Vec::new(),
                unrecoverable_demands: Vec::new(),
                witness: Some(json!({ "code": "duplicate-carrier-element" })),
                residual_tags: None,
                repair_cost: None,
                cost_budget: input.cost_budget,
                uniqueness_claimed: false,
                native_lean_cross_check: None,
                notes: vec!["carrier contains duplicate elements".to_owned()],
            });
        }
        carrier_keys.push(key);
    }

    // Object-form tables and residual_tags are keyed by `elem_str_key`; it must
    // be injective on the carrier (e.g. `0` and `"0"` collide), else refuse.
    let mut str_seen = HashSet::new();
    for elem in &input.carrier {
        if !str_seen.insert(elem_str_key(elem)?) {
            return Ok(early_refusal(
                input,
                demand_names,
                transition_names,
                json!({ "code": "carrier-key-collision" }),
                "carrier elements collide under the table string key".to_owned(),
            ));
        }
    }
    if let Some(budget) = input.cost_budget {
        if !budget.is_finite() {
            return Ok(early_refusal(
                input,
                demand_names,
                transition_names,
                json!({ "code": "invalid-cost-budget" }),
                "cost_budget must be a finite number".to_owned(),
            ));
        }
    }

    let rep_tbl = match parse_table(&input.carrier, &carrier_keys, &input.report, "report") {
        Ok(t) => t,
        Err(detail) => {
            return Ok(CompressionReceipt {
                schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                authority_effect: "None".to_owned(),
                outcome: "REFUSED".to_owned(),
                demand_names,
                transition_names,
                retained_classes: 0,
                forgotten_pairs: 0,
                carrier_size: input.carrier.len(),
                recoverable_demands: Vec::new(),
                unrecoverable_demands: Vec::new(),
                witness: Some(json!({
                    "code": "invalid-or-partial-input",
                    "detail": detail,
                })),
                residual_tags: None,
                repair_cost: None,
                cost_budget: input.cost_budget,
                uniqueness_claimed: false,
                native_lean_cross_check: None,
                notes: vec![detail],
            });
        }
    };

    let mut dem_tbls: Vec<(String, Vec<Value>)> = Vec::with_capacity(input.demands.len());
    for (dname, dval) in &input.demands {
        match parse_table(
            &input.carrier,
            &carrier_keys,
            dval,
            &format!("demand {dname:?}"),
        ) {
            Ok(t) => dem_tbls.push((dname.clone(), t)),
            Err(detail) => {
                return Ok(CompressionReceipt {
                    schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                    authority_effect: "None".to_owned(),
                    outcome: "REFUSED".to_owned(),
                    demand_names,
                    transition_names,
                    retained_classes: 0,
                    forgotten_pairs: 0,
                    carrier_size: input.carrier.len(),
                    recoverable_demands: Vec::new(),
                    unrecoverable_demands: Vec::new(),
                    witness: Some(json!({
                        "code": "invalid-or-partial-input",
                        "detail": detail,
                    })),
                    residual_tags: None,
                    repair_cost: None,
                    cost_budget: input.cost_budget,
                    uniqueness_claimed: false,
                    native_lean_cross_check: None,
                    notes: vec![detail],
                });
            }
        }
    }

    let init_classes = distinct_value_count(&rep_tbl)?;
    let forgotten = forgotten_pair_count(&rep_tbl);

    let mut trans_tbls: Vec<(String, Vec<usize>)> = Vec::new();
    let mut missing_filled: BTreeMap<String, usize> = BTreeMap::new();
    if let Some(ref trans_map) = input.transitions {
        if !matches!(
            input.missing_policy.as_str(),
            "reject" | "self_loop" | "unresolved"
        ) {
            let detail = format!("unknown missing_policy: {:?}", input.missing_policy);
            return Ok(CompressionReceipt {
                schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                authority_effect: "None".to_owned(),
                outcome: "REFUSED".to_owned(),
                demand_names,
                transition_names,
                retained_classes: init_classes,
                forgotten_pairs: forgotten,
                carrier_size: input.carrier.len(),
                recoverable_demands: Vec::new(),
                unrecoverable_demands: Vec::new(),
                witness: Some(json!({
                    "code": "invalid-or-partial-input",
                    "detail": detail,
                })),
                residual_tags: None,
                repair_cost: None,
                cost_budget: input.cost_budget,
                uniqueness_claimed: false,
                native_lean_cross_check: None,
                notes: vec![detail],
            });
        }
        let refine_policy = if input.missing_policy == "self_loop" {
            "self_loop"
        } else {
            "reject"
        };
        for (tname, tval) in trans_map {
            match parse_transition_table(&input.carrier, &carrier_keys, tval, tname, refine_policy)
            {
                Ok((tbl, filled)) => {
                    if filled > 0 {
                        missing_filled.insert(tname.clone(), filled);
                    }
                    trans_tbls.push((tname.clone(), tbl));
                }
                Err(detail) => {
                    let is_outside = detail.contains("lies outside the carrier");
                    if input.missing_policy == "unresolved"
                        && !is_outside
                        && detail.contains("partial")
                    {
                        return Ok(CompressionReceipt {
                            schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                            authority_effect: "None".to_owned(),
                            outcome: "UNRESOLVED".to_owned(),
                            demand_names,
                            transition_names,
                            retained_classes: init_classes,
                            forgotten_pairs: forgotten,
                            carrier_size: input.carrier.len(),
                            recoverable_demands: Vec::new(),
                            unrecoverable_demands: Vec::new(),
                            witness: Some(json!({
                                "code": "partial-transition",
                                "detail": detail,
                            })),
                            residual_tags: None,
                            repair_cost: None,
                            cost_budget: input.cost_budget,
                            uniqueness_claimed: false,
                            native_lean_cross_check: None,
                            notes: vec![detail],
                        });
                    }
                    let code = if is_outside {
                        "transition-outside-carrier"
                    } else {
                        "invalid-or-partial-input"
                    };
                    return Ok(CompressionReceipt {
                        schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                        authority_effect: "None".to_owned(),
                        outcome: "REFUSED".to_owned(),
                        demand_names,
                        transition_names,
                        retained_classes: init_classes,
                        forgotten_pairs: forgotten,
                        carrier_size: input.carrier.len(),
                        recoverable_demands: Vec::new(),
                        unrecoverable_demands: Vec::new(),
                        witness: Some(json!({
                            "code": code,
                            "detail": detail,
                        })),
                        residual_tags: None,
                        repair_cost: None,
                        cost_budget: input.cost_budget,
                        uniqueness_claimed: false,
                        native_lean_cross_check: None,
                        notes: vec![detail],
                    });
                }
            }
        }
    }

    let obs = find_obstructions_indexed(&input.carrier, &rep_tbl, &dem_tbls, &trans_tbls)?;

    let mut recoverable = Vec::new();
    let mut unrecoverable = Vec::new();
    for (dname, dmap) in &dem_tbls {
        let mut bad = false;
        for i in 0..input.carrier.len() {
            for j in (i + 1)..input.carrier.len() {
                if rep_tbl[i] == rep_tbl[j] && dmap[i] != dmap[j] {
                    bad = true;
                    break;
                }
            }
            if bad {
                break;
            }
        }
        if bad {
            unrecoverable.push(dname.clone());
        } else {
            recoverable.push(dname.clone());
        }
    }

    if obs.counterexamples.is_empty() {
        return Ok(CompressionReceipt {
            schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
            authority_effect: "None".to_owned(),
            outcome: "ACCEPTED".to_owned(),
            demand_names,
            transition_names,
            retained_classes: init_classes,
            forgotten_pairs: forgotten,
            carrier_size: input.carrier.len(),
            recoverable_demands: recoverable,
            unrecoverable_demands: Vec::new(),
            witness: None,
            residual_tags: None,
            repair_cost: Some(0),
            cost_budget: input.cost_budget,
            uniqueness_claimed: false,
            native_lean_cross_check: None,
            notes: vec![
                "report preserves all declared demands and transition stability on this finite carrier".to_owned(),
            ],
        });
    }

    let first_witness = serde_json::to_value(&obs.counterexamples[0])
        .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;

    if !input.allow_repair {
        return Ok(CompressionReceipt {
            schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
            authority_effect: "None".to_owned(),
            outcome: "REFUSED".to_owned(),
            demand_names,
            transition_names,
            retained_classes: init_classes,
            forgotten_pairs: forgotten,
            carrier_size: input.carrier.len(),
            recoverable_demands: recoverable,
            unrecoverable_demands: unrecoverable,
            witness: Some(first_witness),
            residual_tags: None,
            repair_cost: None,
            cost_budget: input.cost_budget,
            uniqueness_claimed: false,
            native_lean_cross_check: None,
            notes: vec!["obstructed and repair disabled; refusal retains witness".to_owned()],
        });
    }

    let mut readouts = Vec::with_capacity(1 + dem_tbls.len());
    readouts.push(rep_tbl);
    for (_, dt) in &dem_tbls {
        readouts.push(dt.clone());
    }
    let trans_tables: Vec<Vec<usize>> = trans_tbls.iter().map(|(_, t)| t.clone()).collect();
    let ref_res = refine_partition_indexed(
        &input.carrier,
        &readouts,
        &transition_names,
        &trans_tables,
        missing_filled,
    )?;

    let block_of = block_index_of(input.carrier.len(), &ref_res.partition);
    let repaired_report: Vec<Value> = block_of.iter().map(|&b| json!(b)).collect();
    let new_classes = ref_res.partition.len();
    let repair_cost = u64::try_from(new_classes)
        .ok()
        .zip(u64::try_from(init_classes).ok())
        .and_then(|(n, i)| n.checked_sub(i))
        .ok_or_else(|| {
            EngineError::new(
                "repair-cost-invariant",
                format!("refinement produced {new_classes} classes, fewer than the {init_classes} report classes"),
            )
        })?;

    if let Some(budget) = input.cost_budget {
        if cost_exceeds_budget(repair_cost, budget) {
            let budget_str = if budget.is_finite() && budget.fract() == 0.0 {
                format!("{budget:.1}")
            } else {
                budget.to_string()
            };
            return Ok(CompressionReceipt {
                schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
                authority_effect: "None".to_owned(),
                outcome: "REFUSED".to_owned(),
                demand_names,
                transition_names,
                retained_classes: init_classes,
                forgotten_pairs: forgotten,
                carrier_size: input.carrier.len(),
                recoverable_demands: recoverable,
                unrecoverable_demands: unrecoverable,
                witness: Some(first_witness),
                residual_tags: None,
                repair_cost: Some(repair_cost),
                cost_budget: input.cost_budget,
                uniqueness_claimed: false,
                native_lean_cross_check: None,
                notes: vec![format!(
                    "repair adds {} classes, exceeding cost_budget={budget_str}",
                    repair_cost
                )],
            });
        }
    }

    let recheck =
        find_obstructions_indexed(&input.carrier, &repaired_report, &dem_tbls, &trans_tbls)?;
    if !recheck.counterexamples.is_empty() {
        let re_w = serde_json::to_value(&recheck.counterexamples[0])
            .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;
        return Ok(CompressionReceipt {
            schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
            authority_effect: "None".to_owned(),
            outcome: "UNRESOLVED".to_owned(),
            demand_names,
            transition_names,
            retained_classes: new_classes,
            forgotten_pairs: forgotten_pair_count(&repaired_report),
            carrier_size: input.carrier.len(),
            recoverable_demands: recoverable,
            unrecoverable_demands: unrecoverable,
            witness: Some(re_w),
            residual_tags: None,
            repair_cost: Some(repair_cost),
            cost_budget: input.cost_budget,
            uniqueness_claimed: false,
            native_lean_cross_check: None,
            notes: vec!["repaired partition failed re-verification".to_owned()],
        });
    }

    let mut residual_tags = BTreeMap::new();
    for (idx, elem) in input.carrier.iter().enumerate() {
        let sk = elem_str_key(elem)?;
        residual_tags.insert(sk, block_of[idx]);
    }

    Ok(CompressionReceipt {
        schema: COMPRESSION_RECEIPT_SCHEMA.to_owned(),
        authority_effect: "None".to_owned(),
        outcome: "REPAIRED_WITH_RESIDUAL".to_owned(),
        demand_names: demand_names.clone(),
        transition_names,
        retained_classes: new_classes,
        forgotten_pairs: forgotten_pair_count(&repaired_report),
        carrier_size: input.carrier.len(),
        recoverable_demands: demand_names,
        unrecoverable_demands: Vec::new(),
        witness: Some(first_witness),
        residual_tags: Some(residual_tags),
        repair_cost: Some(repair_cost),
        cost_budget: input.cost_budget,
        uniqueness_claimed: false,
        native_lean_cross_check: None,
        notes: vec![
            "repaired by finite coarsest stable refinement; uniqueness applies only to the partition kernel on this finite closed carrier, not to arbitrary encodings".to_owned(),
        ],
    })
}

/// Partition-word helper for LLR append obstruction/refinement (`obstruction.py:partition_word`).
pub fn partition_word(values: &[i64]) -> Vec<usize> {
    let mut labels = HashMap::new();
    let mut word = Vec::with_capacity(values.len());
    for &v in values {
        let next_id = labels.len();
        let id = *labels.entry(v).or_insert(next_id);
        word.push(id);
    }
    word
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compress_accepts_preserved_demand_and_repairs_obstructed_with_residual() {
        let accepted_in = CompressInput {
            carrier: vec![json!(0), json!(1), json!(2), json!(3)],
            report: json!({"0": "even", "1": "odd", "2": "even", "3": "odd"}),
            demands: BTreeMap::from([(
                "parity".to_owned(),
                json!({"0": 0, "1": 1, "2": 0, "3": 1}),
            )]),
            transitions: Some(BTreeMap::from([(
                "add2".to_owned(),
                json!({"0": 2, "1": 3, "2": 0, "3": 1}),
            )])),
            allow_repair: true,
            cost_budget: None,
            missing_policy: "reject".to_owned(),
        };
        let acc = compress_under_demand(&accepted_in).unwrap();
        assert_eq!(acc.outcome, "ACCEPTED");
        assert_eq!(acc.retained_classes, 2);
        assert_eq!(acc.forgotten_pairs, 2);
        assert!(!acc.uniqueness_claimed);

        let obstructed_in = CompressInput {
            carrier: vec![json!("a"), json!("b"), json!("c")],
            report: json!({"a": 0, "b": 0, "c": 1}),
            demands: BTreeMap::from([("tag".to_owned(), json!({"a": 0, "b": 0, "c": 1}))]),
            transitions: Some(BTreeMap::from([(
                "step".to_owned(),
                json!({"a": "c", "b": "b", "c": "c"}),
            )])),
            allow_repair: true,
            cost_budget: None,
            missing_policy: "reject".to_owned(),
        };
        let repaired = compress_under_demand(&obstructed_in).unwrap();
        assert_eq!(repaired.outcome, "REPAIRED_WITH_RESIDUAL");
        assert_eq!(repaired.retained_classes, 3);
        assert_eq!(repaired.repair_cost, Some(1));
        assert!(!repaired.uniqueness_claimed);
        let tags = repaired.residual_tags.unwrap();
        assert_ne!(tags["a"], tags["b"]);

        let mut no_repair = obstructed_in.clone();
        no_repair.allow_repair = false;
        let refused = compress_under_demand(&no_repair).unwrap();
        assert_eq!(refused.outcome, "REFUSED");
        assert!(refused.witness.is_some());

        let mut tight_budget = obstructed_in;
        tight_budget.cost_budget = Some(0.0);
        let over_budget = compress_under_demand(&tight_budget).unwrap();
        assert_eq!(over_budget.outcome, "REFUSED");
        assert_eq!(over_budget.repair_cost, Some(1));
    }

    #[test]
    fn llr_append_example_splits_7_and_8_under_refinement() {
        let input = CompressInput {
            carrier: vec![json!("7"), json!("8"), json!("77"), json!("87")],
            report: json!({"7": [0], "8": [0], "77": [0, 0], "87": [0, 1]}),
            demands: BTreeMap::new(),
            transitions: Some(BTreeMap::from([(
                "append_7".to_owned(),
                json!({"7": "77", "8": "87", "77": "77", "87": "87"}),
            )])),
            allow_repair: true,
            cost_budget: None,
            missing_policy: "reject".to_owned(),
        };
        let receipt = compress_under_demand(&input).unwrap();
        assert_eq!(receipt.outcome, "REPAIRED_WITH_RESIDUAL");
        assert_eq!(receipt.retained_classes, 4);
        assert_eq!(receipt.forgotten_pairs, 0);
    }
}

#[cfg(test)]
mod phase03_compress_tests {
    use super::*;

    fn obstructed(budget: Option<f64>) -> CompressInput {
        CompressInput {
            carrier: vec![json!("a"), json!("b"), json!("c")],
            report: json!({"a": 0, "b": 0, "c": 1}),
            demands: BTreeMap::from([("tag".to_owned(), json!({"a": 0, "b": 0, "c": 1}))]),
            transitions: Some(BTreeMap::from([(
                "step".to_owned(),
                json!({"a": "c", "b": "b", "c": "c"}),
            )])),
            allow_repair: true,
            cost_budget: budget,
            missing_policy: "reject".to_owned(),
        }
    }

    fn witness_code(r: &CompressionReceipt) -> Option<String> {
        r.witness
            .as_ref()
            .and_then(|w| w.get("code"))
            .and_then(Value::as_str)
            .map(str::to_owned)
    }

    // F1: carrier elements whose table string keys collide are refused.
    #[test]
    fn f1_carrier_string_key_collision_is_refused() {
        let object_form = CompressInput {
            carrier: vec![json!(0), json!("0")],
            report: json!({"0": 0}),
            demands: BTreeMap::from([("d".to_owned(), json!({"0": 1}))]),
            transitions: None,
            allow_repair: true,
            cost_budget: None,
            missing_policy: "reject".to_owned(),
        };
        let r = compress_under_demand(&object_form).unwrap();
        assert_eq!(r.outcome, "REFUSED");
        assert_eq!(witness_code(&r).as_deref(), Some("carrier-key-collision"));

        let array_form = CompressInput {
            carrier: vec![json!(0), json!("0")],
            report: json!([[0, 0], ["0", 0]]),
            demands: BTreeMap::from([("d".to_owned(), json!([[0, 0], ["0", 1]]))]),
            transitions: None,
            allow_repair: true,
            cost_budget: None,
            missing_policy: "reject".to_owned(),
        };
        let r = compress_under_demand(&array_form).unwrap();
        assert_eq!(r.outcome, "REFUSED");
        assert_eq!(witness_code(&r).as_deref(), Some("carrier-key-collision"));
    }

    // F2: non-finite budgets are refused; negative budgets admit no repair.
    #[test]
    fn f2_non_finite_and_negative_budgets_never_admit_repair() {
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let r = compress_under_demand(&obstructed(Some(bad))).unwrap();
            assert_eq!(r.outcome, "REFUSED", "budget {bad}");
            assert_eq!(
                witness_code(&r).as_deref(),
                Some("invalid-cost-budget"),
                "budget {bad}"
            );
            assert_eq!(r.repair_cost, None);
        }
        let r = compress_under_demand(&obstructed(Some(-1.0))).unwrap();
        assert_eq!(r.outcome, "REFUSED");
        let r = compress_under_demand(&obstructed(Some(0.5))).unwrap();
        assert_eq!(r.outcome, "REFUSED");
        let r = compress_under_demand(&obstructed(Some(1.0))).unwrap();
        assert_eq!(r.outcome, "REPAIRED_WITH_RESIDUAL");
    }

    // F3: repair_cost is an exact integer in the receipt JSON.
    #[test]
    fn f3_repair_cost_is_exact_integer() {
        let r = compress_under_demand(&obstructed(None)).unwrap();
        let v = serde_json::to_value(&r).unwrap();
        assert!(v["repair_cost"].is_u64(), "{}", v["repair_cost"]);
        assert_eq!(v["repair_cost"].as_u64(), Some(1));
    }
}
