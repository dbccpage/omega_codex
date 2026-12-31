//! `aleph-ir mine-schemas`: held-out schema mining, binary DAG archives,
//! full-cost byte ledger and the bounded e-graph prototype
//! (ALEPHIR_REFACTOR_009, TARGET 009).
//!
//! AuthorityEffect: None.
//!
//! Discipline (from `experiments/substitution_compression`): schemas are
//! mined and selected on the train split only; the held-out split is touched
//! once, to match and measure. Every archive is decoded again and every
//! statement it carries is rebuilt and compared with the exported statement
//! (name, level-parameter count, type tree by canonical JSON); one mismatch
//! refuses the whole run. Bytes are measured with TARGET 004's compressors
//! (zlib level 9, zstd level 19), and the decoder's source is charged.

use crate::domain::expr::canonical_json;
use crate::domain::egraph::{cluster_statements, rules_from_record, EGraphReport, RuleRefusal};
use crate::domain::schema_codec::{self, Archive, Entry, EntryBody, DECODER_SOURCE};
use crate::domain::schema_mine::{
    canonical_schema, check_tree, generalize, HoleKind, instantiate, match_schema, template_weight, tree_size, Schema,
};
use crate::infrastructure::account_io::{zlib9_len, zstd19_len};
use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome, RefusalReason};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

pub const MINE_SCHEMAS_SCHEMA: &str = "aleph_ir.mine-schemas/v1";
const SCHEMA_MINE_SOURCE: &str = include_str!("../domain/schema_mine.rs");

#[derive(Clone, Debug)]
pub struct MineOptions {
    pub train: Vec<PathBuf>,
    pub heldout: Vec<PathBuf>,
    pub rules: Vec<PathBuf>,
    pub train_sources: Vec<PathBuf>,
    pub heldout_sources: Vec<PathBuf>,
    pub out_dir: Option<PathBuf>,
    /// Each train statement is generalized with this many neighbours in its group.
    pub pair_window: usize,
    /// A schema needs at least this many non-hole expression nodes.
    pub min_weight: usize,
    pub max_candidates: usize,
    pub egraph_node_budget: usize,
    pub egraph_iterations: usize,
    pub limit: usize,
}

impl Default for MineOptions {
    fn default() -> Self {
        Self {
            train: vec![],
            heldout: vec![],
            rules: vec![],
            train_sources: vec![],
            heldout_sources: vec![],
            out_dir: None,
            pair_window: 4,
            min_weight: 4,
            max_candidates: 400,
            egraph_node_budget: 200_000,
            egraph_iterations: 8,
            limit: 20,
        }
    }
}

#[derive(Clone, Debug)]
struct Stmt {
    name: String,
    level_count: u64,
    tree: Value,
    valid: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct InputFile {
    pub path: String,
    pub sha256: String,
    pub records: usize,
}

#[derive(Clone, Debug, Serialize, Default)]
pub struct Bytes {
    pub raw: u64,
    pub zlib9: u64,
    pub zstd19: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct SplitLedger {
    pub statements: usize,
    pub invalid_statements: usize,
    pub matched: usize,
    pub encoded_by_schema: usize,
    /// Statements encoded by a schema with at least `2 * min_weight` non-hole
    /// nodes: excludes the binder-prefix-only templates that dominate counts.
    pub encoded_by_heavy_schema: usize,
    /// `[encoded_by_schema, statements]`, exact integers.
    pub match_rate: [usize; 2],
    pub baseline_dag: Bytes,
    pub schema_archive: Bytes,
    pub lean_source: Option<Bytes>,
    pub lean_source_files: usize,
    pub reconstructed_exactly: usize,
    /// Held-out statements equal (level count and canonical tree) to a
    /// training statement: not held-out evidence, left out of `statements`
    /// and the archives (review 1872 F8). Always 0 for the training split.
    pub cross_split_twins: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct SchemaRow {
    pub index: usize,
    pub weight: usize,
    pub holes: usize,
    pub pattern_holes: usize,
    pub level_holes: usize,
    pub train_uses: usize,
    pub heldout_uses: usize,
    pub template: Value,
}

#[derive(Clone, Debug, Serialize)]
pub struct MiningStats {
    pub groups: usize,
    pub pairs_tried: usize,
    pub refusals: BTreeMap<String, usize>,
    pub identical_pairs: usize,
    pub below_min_weight: usize,
    pub candidates: usize,
    pub candidates_evaluated: usize,
    pub accepted: usize,
    /// Hole kinds over all accepted schemas: closed, pattern, level.
    pub accepted_hole_kinds: [usize; 3],
}

#[derive(Clone, Debug, Serialize)]
pub struct Decoder {
    pub codec_source_bytes: u64,
    pub codec_source_zstd19: u64,
    pub schema_source_bytes: u64,
    pub schema_source_zstd19: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct Verdict {
    /// held-out: schema archive zstd19 + schema decoder zstd19 vs baseline DAG zstd19 (codec charged to both)
    pub heldout_schema_vs_dag_zstd19: [u64; 2],
    pub heldout_schema_beats_dag: bool,
    pub heldout_schema_vs_lean_zstd19: Option<[u64; 2]>,
    pub heldout_schema_beats_lean_zstd19: Option<bool>,
}

#[derive(Clone, Debug, Serialize)]
pub struct MineReport {
    pub schema: &'static str,
    pub inputs: BTreeMap<String, Vec<InputFile>>,
    pub duplicate_names_dropped: usize,
    pub mining: MiningStats,
    pub train: SplitLedger,
    pub heldout: SplitLedger,
    pub decoder: Decoder,
    pub verdict: Verdict,
    pub schemas: Vec<SchemaRow>,
    pub egraph: Option<EGraphReport>,
    pub rule_refusals: Vec<RuleRefusal>,
    pub rules_admitted: Vec<String>,
    pub archives_written: Vec<String>,
    pub non_claims: Vec<&'static str>,
}

fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

fn io(e: impl std::fmt::Display, p: &std::path::Path) -> EngineError {
    EngineError::new("io", format!("{}: {e}", p.display()))
}

fn read_records(paths: &[PathBuf]) -> Result<(Vec<Value>, Vec<InputFile>), EngineError> {
    let mut out = vec![];
    let mut files = vec![];
    use crate::infrastructure::memory_cap;
    // Mining holds every statement in memory: refuse up front when the
    // files cannot fit (parsed JSON is held about 12x its text size).
    let total: u64 = paths.iter().filter_map(|p| std::fs::metadata(p).ok()).map(|m| m.len()).sum();
    memory_cap::admit_bytes("mine-schemas: reading records", total, 12)?;
    for p in paths {
        let bytes = std::fs::read(p).map_err(|e| io(e, p))?;
        let text = std::str::from_utf8(&bytes).map_err(|e| io(e, p))?;
        let mut n = 0;
        for (i, line) in text.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            if i % 1024 == 0 {
                memory_cap::guard("mine-schemas: reading records")?;
            }
            let v = parse_json_bounded(line, MAX_JSON_DEPTH)
                .map_err(|e| EngineError::new("malformed-record", format!("{}:{}: {e}", p.display(), i + 1)))?;
            out.push(v);
            n += 1;
        }
        files.push(InputFile { path: p.display().to_string(), sha256: sha256_hex(&bytes), records: n });
    }
    Ok((out, files))
}

fn to_stmts(recs: &[Value], seen: &mut BTreeSet<String>, dropped: &mut usize) -> Result<Vec<Stmt>, EngineError> {
    let mut out = vec![];
    for r in recs {
        let name = r
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| EngineError::new("malformed-record", "record without a string name"))?
            .to_owned();
        let tree = r
            .as_object()
            .map(|o| crate::domain::shared_expr::type_tree_of(o, crate::domain::shared_expr::DEFAULT_TREE_NODES))
            .transpose()
            .map_err(|e| EngineError::new("malformed-record", format!("{name}: {}", e.refusal().detail)))?
            .flatten()
            .ok_or_else(|| EngineError::new("malformed-record", format!("{name}: no type_tree")))?;
        let level_count = r
            .get("level_params")
            .and_then(Value::as_array)
            .ok_or_else(|| EngineError::new("malformed-record", format!("{name}: no level_params")))?
            .len() as u64;
        if !seen.insert(name.clone()) {
            *dropped += 1;
            continue;
        }
        let valid = check_tree(&tree, 0, level_count).is_ok();
        out.push(Stmt { name, level_count, tree, valid });
    }
    Ok(out)
}

fn group_key(t: &Value) -> String {
    let mut body = t;
    let mut n = 0;
    while body.get(0).and_then(Value::as_str) == Some("pi") {
        body = &body[3];
        n += 1;
    }
    while body.get(0).and_then(Value::as_str) == Some("@") {
        body = &body[1];
    }
    let head = match body.get(0).and_then(Value::as_str) {
        Some("c") => body[1].to_string(),
        Some(t) => t.to_owned(),
        None => String::new(),
    };
    format!("{n}|{head}")
}

fn subst_cost(s: &[Value]) -> usize {
    // expression nodes plus one per level value
    s.iter().map(|v| tree_size(v).max(1)).sum()
}

/// Best schema for a statement: the smallest substitution, only if smaller
/// than the statement itself.
fn best(schemas: &[Schema], st: &Stmt) -> Option<(usize, Vec<Value>)> {
    if !st.valid {
        return None;
    }
    let own = tree_size(&st.tree);
    let mut found: Option<(usize, Vec<Value>, usize)> = None;
    for (i, s) in schemas.iter().enumerate() {
        if let Some(sub) = match_schema(s, &st.tree) {
            let c = subst_cost(&sub) + 1;
            if c < own && found.as_ref().map_or(true, |f| c < f.2) {
                found = Some((i, sub, c));
            }
        }
    }
    found.map(|(i, s, _)| (i, s))
}

fn archive(schemas: &[Schema], stmts: &[Stmt], choice: &[Option<(usize, Vec<Value>)>]) -> Archive {
    Archive {
        schemas: schemas.to_vec(),
        entries: stmts
            .iter()
            .zip(choice)
            .map(|(st, ch)| Entry {
                name: Value::String(st.name.clone()),
                level_count: st.level_count,
                body: match ch {
                    Some((i, sub)) => EntryBody::Instance { schema: *i, subst: sub.clone() },
                    None => EntryBody::Literal(st.tree.clone()),
                },
            })
            .collect(),
    }
}

fn enc(a: &Archive) -> Result<Vec<u8>, EngineError> {
    schema_codec::encode(a).map_err(|e| EngineError::new("encode", e))
}

fn measure(b: &[u8]) -> Result<Bytes, EngineError> {
    Ok(Bytes { raw: b.len() as u64, zlib9: zlib9_len(b)?, zstd19: zstd19_len(b)? })
}

/// Decode `bytes` and rebuild every statement; count exact matches or refuse.
fn verify_archive(bytes: &[u8], stmts: &[Stmt]) -> Result<usize, RefusalReason> {
    let a = schema_codec::decode(bytes).map_err(|e| RefusalReason::new("archive-decode", e))?;
    if a.entries.len() != stmts.len() {
        return Err(RefusalReason::new("archive-entry-count", format!("{} vs {}", a.entries.len(), stmts.len())));
    }
    for (e, st) in a.entries.iter().zip(stmts) {
        let tree = match &e.body {
            EntryBody::Literal(t) => t.clone(),
            EntryBody::Instance { schema, subst } => instantiate(&a.schemas[*schema], subst, e.level_count)
                .map_err(|r| RefusalReason::new("reconstruction-refused", format!("{}: {} {}", st.name, r.code, r.detail)))?,
        };
        if e.name != Value::String(st.name.clone()) || e.level_count != st.level_count || tree != st.tree {
            return Err(RefusalReason::new("reconstruction-mismatch", st.name.clone()));
        }
    }
    Ok(stmts.len())
}

/// ALEPHIR_REFACTOR_010: every statement an archive rebuilds, in entry order,
/// as `{"name", "level_count", "type_tree"}` lines for `aleph-blind-replay
/// replay --statement-from`. The archive carries no binder or universe
/// names; the blind replay compares the rebuilt statement with the oracle
/// modulo those names. Decoding is the Phase 09 decoder (fail closed).
pub fn archive_statements(bytes: &[u8]) -> Result<Vec<Value>, RefusalReason> {
    let a = schema_codec::decode(bytes).map_err(|e| RefusalReason::new("archive-decode", e))?;
    let mut out = Vec::with_capacity(a.entries.len());
    for (i, e) in a.entries.iter().enumerate() {
        let tree = match &e.body {
            EntryBody::Literal(t) => t.clone(),
            EntryBody::Instance { schema, subst } => {
                let s = a.schemas.get(*schema).ok_or_else(|| {
                    RefusalReason::new("archive-decode", format!("entry {i}: schema {schema} out of range"))
                })?;
                instantiate(s, subst, e.level_count).map_err(|r| {
                    RefusalReason::new("reconstruction-refused", format!("entry {i}: {} {}", r.code, r.detail))
                })?
            }
        };
        out.push(serde_json::json!({"name": e.name, "level_count": e.level_count, "type_tree": tree}));
    }
    Ok(out)
}

fn lean_bytes(paths: &[PathBuf]) -> Result<Option<Bytes>, EngineError> {
    if paths.is_empty() {
        return Ok(None);
    }
    let total: u64 = paths.iter().filter_map(|p| std::fs::metadata(p).ok()).map(|m| m.len()).sum();
    crate::infrastructure::memory_cap::admit_bytes("mine-schemas: .lean baseline", total, 3)?;
    let mut concat = vec![];
    for p in paths {
        concat.extend(std::fs::read(p).map_err(|e| io(e, p))?);
    }
    Ok(Some(measure(&concat)?))
}

pub fn mine_schemas(opts: &MineOptions) -> EngineResult<MineReport> {
    if opts.train.is_empty() || opts.heldout.is_empty() {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "split-required",
            "both --train and --heldout are required; held-out data is never mined",
        )));
    }
    let (train_recs, train_files) = read_records(&opts.train)?;
    let (held_recs, held_files) = read_records(&opts.heldout)?;
    let mut seen = BTreeSet::new();
    let mut dropped = 0;
    let train_all = to_stmts(&train_recs, &mut seen, &mut dropped)?;
    let held_all = to_stmts(&held_recs, &mut seen, &mut dropped)?;
    // Review 1872 F8: ill-scoped statements (a loose bound variable, a bad
    // universe index) are counted but never archived or counted as
    // reconstructed; a held-out statement equal to a training one is a
    // cross-split twin, not held-out evidence.
    let skey = |s: &Stmt| format!("{}|{}", s.level_count, canonical_json(&s.tree).unwrap_or_else(|_| s.tree.to_string()));
    let train_invalid = train_all.iter().filter(|s| !s.valid).count();
    let held_invalid = held_all.iter().filter(|s| !s.valid).count();
    let train: Vec<Stmt> = train_all.into_iter().filter(|s| s.valid).collect();
    let train_keys: BTreeSet<String> = train.iter().map(skey).collect();
    let mut twins = 0usize;
    let held: Vec<Stmt> = held_all
        .into_iter()
        .filter(|s| s.valid)
        .filter(|s| {
            let twin = train_keys.contains(&skey(s));
            twins += usize::from(twin);
            !twin
        })
        .collect();

    // ---- candidates (train only)
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, st) in train.iter().enumerate().filter(|(_, s)| s.valid) {
        groups.entry(group_key(&st.tree)).or_default().push(i);
    }
    let mut stats = MiningStats {
        groups: groups.len(),
        pairs_tried: 0,
        refusals: BTreeMap::new(),
        identical_pairs: 0,
        below_min_weight: 0,
        candidates: 0,
        candidates_evaluated: 0,
        accepted: 0,
        accepted_hole_kinds: [0; 3],
    };
    let mut cands: BTreeMap<String, (Schema, usize)> = BTreeMap::new();
    for members in groups.values_mut() {
        crate::infrastructure::memory_cap::guard("mine-schemas: candidate generation")?;
        members.sort_by_key(|i| (tree_size(&train[*i].tree), train[*i].tree.to_string()));
        for (k, &i) in members.iter().enumerate() {
            for &j in members.iter().skip(k + 1).take(opts.pair_window) {
                stats.pairs_tried += 1;
                let (a, b) = (&train[i], &train[j]);
                match generalize(&a.tree, a.level_count, &b.tree, b.level_count) {
                    Err(r) => *stats.refusals.entry(r.code.to_owned()).or_insert(0) += 1,
                    Ok(g) if g.schema.holes.is_empty() => stats.identical_pairs += 1,
                    Ok(g) if template_weight(&g.schema.template) < opts.min_weight => stats.below_min_weight += 1,
                    Ok(g) => {
                        let s = canonical_schema(&g.schema);
                        let key = serde_json::to_string(&(&s.template, &s.holes)).unwrap_or_default();
                        cands.entry(key).or_insert((s, 0)).1 += 1;
                    }
                }
            }
        }
    }
    stats.candidates = cands.len();

    // ---- score on train, greedy MDL selection by actual archive bytes
    let mut scored: Vec<(i64, Schema)> = vec![];
    for (s, _) in cands.into_values() {
        crate::infrastructure::memory_cap::guard("mine-schemas: scoring")?;
        let w = tree_size(&s.template) as i64;
        let mut gain = -w;
        for st in train.iter().filter(|s| s.valid) {
            if let Some(sub) = match_schema(&s, &st.tree) {
                gain += tree_size(&st.tree) as i64 - subst_cost(&sub) as i64 - 1;
            }
        }
        if gain > 0 {
            scored.push((gain, s));
        }
    }
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.template.to_string().cmp(&b.1.template.to_string())));
    scored.truncate(opts.max_candidates);
    stats.candidates_evaluated = scored.len();

    let mut accepted: Vec<Schema> = vec![];
    let mut choice: Vec<Option<(usize, Vec<Value>)>> = vec![None; train.len()];
    let mut cost: Vec<usize> = train.iter().map(|st| tree_size(&st.tree)).collect();
    let mut cur = enc(&archive(&accepted, &train, &choice))?.len();
    for (_, s) in scored {
        // Incremental: only statements the new schema encodes more cheaply switch.
        let idx = accepted.len();
        let mut new_choice = choice.clone();
        let mut new_cost = cost.clone();
        let mut uses = 0;
        for (k, st) in train.iter().enumerate().filter(|(_, s)| s.valid) {
            if let Some(sub) = match_schema(&s, &st.tree) {
                let c = subst_cost(&sub) + 1;
                if c < new_cost[k] {
                    new_cost[k] = c;
                    new_choice[k] = Some((idx, sub));
                    uses += 1;
                }
            }
        }
        if uses == 0 {
            continue;
        }
        let mut trial = accepted.clone();
        trial.push(s);
        let bytes = enc(&archive(&trial, &train, &new_choice))?.len();
        if bytes < cur {
            accepted = trial;
            choice = new_choice;
            cost = new_cost;
            cur = bytes;
        }
    }
    stats.accepted = accepted.len();
    for h in accepted.iter().flat_map(|s| &s.holes) {
        stats.accepted_hole_kinds[match h.kind {
            HoleKind::Closed => 0,
            HoleKind::Pattern => 1,
            HoleKind::Level => 2,
        }] += 1;
    }
    let heavy: Vec<bool> = accepted.iter().map(|s| template_weight(&s.template) >= 2 * opts.min_weight).collect();

    // ---- held-out: match only
    let held_choice: Vec<_> = held.iter().map(|st| best(&accepted, st)).collect();
    let held_matched = held.iter().filter(|st| st.valid && accepted.iter().any(|s| match_schema(s, &st.tree).is_some())).count();
    let train_matched = train.iter().filter(|st| st.valid && accepted.iter().any(|s| match_schema(s, &st.tree).is_some())).count();

    let none_t = vec![None; train.len()];
    let none_h = vec![None; held.len()];
    let train_base = enc(&archive(&[], &train, &none_t))?;
    let train_arch = enc(&archive(&accepted, &train, &choice))?;
    let held_base = enc(&archive(&[], &held, &none_h))?;
    let held_arch = enc(&archive(&accepted, &held, &held_choice))?;

    let mut exact = [0usize; 4];
    for (k, (b, sts)) in [(&train_base, &train), (&train_arch, &train), (&held_base, &held), (&held_arch, &held)]
        .iter()
        .enumerate()
    {
        match verify_archive(b, sts) {
            Ok(n) => exact[k] = n,
            Err(r) => return Ok(MathematicalOutcome::Refused(r)),
        }
    }

    let decoder = Decoder {
        codec_source_bytes: DECODER_SOURCE.len() as u64,
        codec_source_zstd19: zstd19_len(DECODER_SOURCE.as_bytes())?,
        schema_source_bytes: SCHEMA_MINE_SOURCE.len() as u64,
        schema_source_zstd19: zstd19_len(SCHEMA_MINE_SOURCE.as_bytes())?,
    };
    let ledger = |sts: &[Stmt], ch: &[Option<(usize, Vec<Value>)>], matched: usize, base: &[u8], arch: &[u8], src: &[PathBuf], exact_n: usize, invalid: usize, twins: usize| -> Result<SplitLedger, EngineError> {
        let used = ch.iter().filter(|c| c.is_some()).count();
        let heavy_used = ch.iter().filter(|c| c.as_ref().is_some_and(|c| heavy[c.0])).count();
        Ok(SplitLedger {
            statements: sts.len(),
            invalid_statements: invalid,
            matched,
            encoded_by_schema: used,
            encoded_by_heavy_schema: heavy_used,
            match_rate: [used, sts.len()],
            baseline_dag: measure(base)?,
            schema_archive: measure(arch)?,
            lean_source: lean_bytes(src)?,
            lean_source_files: src.len(),
            reconstructed_exactly: exact_n,
            cross_split_twins: twins,
        })
    };
    let train_l = ledger(&train, &choice, train_matched, &train_base, &train_arch, &opts.train_sources, exact[1], train_invalid, 0)?;
    let held_l = ledger(&held, &held_choice, held_matched, &held_base, &held_arch, &opts.heldout_sources, exact[3], held_invalid, twins)?;

    let cand = held_l.schema_archive.zstd19 + decoder.schema_source_zstd19;
    let verdict = Verdict {
        heldout_schema_vs_dag_zstd19: [cand, held_l.baseline_dag.zstd19],
        heldout_schema_beats_dag: cand < held_l.baseline_dag.zstd19,
        heldout_schema_vs_lean_zstd19: held_l
            .lean_source
            .as_ref()
            .map(|l| [cand + decoder.codec_source_zstd19, l.zstd19]),
        heldout_schema_beats_lean_zstd19: held_l.lean_source.as_ref().map(|l| cand + decoder.codec_source_zstd19 < l.zstd19),
    };

    let mut rows = vec![];
    for (i, s) in accepted.iter().enumerate() {
        rows.push(SchemaRow {
            index: i,
            weight: template_weight(&s.template),
            holes: s.holes.len(),
            pattern_holes: s.holes.iter().filter(|h| h.kind == HoleKind::Pattern).count(),
            level_holes: s.holes.iter().filter(|h| h.kind == HoleKind::Level).count(),
            train_uses: choice.iter().filter(|c| c.as_ref().is_some_and(|c| c.0 == i)).count(),
            heldout_uses: held_choice.iter().filter(|c| c.as_ref().is_some_and(|c| c.0 == i)).count(),
            template: s.template.clone(),
        });
    }
    rows.sort_by_key(|r| std::cmp::Reverse((r.heldout_uses, r.train_uses)));
    rows.truncate(opts.limit);

    // ---- e-graph prototype
    let mut rule_refusals = vec![];
    let mut rules = vec![];
    let (egraph, rules_admitted) = if opts.rules.is_empty() {
        (None, vec![])
    } else {
        let (rule_recs, _) = read_records(&opts.rules)?;
        for r in &rule_recs {
            match rules_from_record(r) {
                Ok(rs) => rules.extend(rs),
                Err(e) => rule_refusals.push(e),
            }
        }
        let all: Vec<(String, Value)> = train
            .iter()
            .chain(&held)
            .filter(|s| s.valid)
            .map(|s| (s.name.clone(), s.tree.clone()))
            .collect();
        let names = rules.iter().map(|r| r.name.clone()).collect();
        (
            Some(cluster_statements(&all, &rules, opts.egraph_node_budget, opts.egraph_iterations, opts.limit)),
            names,
        )
    };

    let mut written = vec![];
    if let Some(dir) = &opts.out_dir {
        std::fs::create_dir_all(dir).map_err(|e| io(e, dir))?;
        for (n, b) in [
            ("train.baseline.asd", &train_base),
            ("train.schemas.asd", &train_arch),
            ("heldout.baseline.asd", &held_base),
            ("heldout.schemas.asd", &held_arch),
        ] {
            let p = dir.join(n);
            let tmp = dir.join(format!("{n}.tmp.{}", std::process::id()));
            std::fs::write(&tmp, b).and_then(|_| std::fs::rename(&tmp, &p)).map_err(|e| io(e, &p))?;
            written.push(p.display().to_string());
        }
    }

    let mut inputs = BTreeMap::new();
    inputs.insert("train".to_owned(), train_files);
    inputs.insert("heldout".to_owned(), held_files);
    Ok(MathematicalOutcome::Accepted(MineReport {
        schema: MINE_SCHEMAS_SCHEMA,
        inputs,
        duplicate_names_dropped: dropped,
        mining: stats,
        train: train_l,
        heldout: held_l,
        decoder,
        verdict,
        schemas: rows,
        egraph,
        rule_refusals,
        rules_admitted,
        archives_written: written,
        non_claims: vec![
            "statements only: proofs are neither encoded nor re-synthesized, so no comparison here supports a Mode M3 compression claim",
            ".lean sources contain proofs, comments and formatting that the archives do not carry; the .lean comparison is reported, not equated",
            "exactness is canonical-JSON equality of exported statements; binder names and mdata are erased by the exporter and outside the claim",
            "no schema is a Lean theorem: a schema is a syntactic template, and no generalized statement was elaborated or proved",
            "Python dag-strings was not rerun; the baseline is this module's binary DAG over the same statements",
        ],
    }))
}
