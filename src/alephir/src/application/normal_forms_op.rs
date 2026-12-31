//! `aleph-ir normal-forms` and `aleph-ir axiom-census` (TARGET 007).
//!
//! AuthorityEffect: None. Reads a corpus database (active declarations) or
//! export JSONL files; writes nothing.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::domain::axiom_census::{run_census, CensusInput, CensusOptions, CensusReport};
use crate::domain::expr::{conclusion_head, peel_pi};
use crate::domain::ir_keys::type_key;
use crate::domain::normalize::{
    l2a_normalize, l2b_key, ClassEvidence, L2A_VERSION, L2B_CONFIDENCE, L2B_VERSION,
};
use crate::domain::shared_expr;
use crate::infrastructure::jsonl::{parse_json_bounded, read_bounded_line, LineRead, MAX_JSON_DEPTH};
use crate::infrastructure::store::{CorpusStore, RefusalOrError};
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome};

pub const NORMAL_FORMS_SCHEMA: &str = "aleph_ir.normal-forms/v1";
const MAX_RECORD_BYTES: usize = 256 * 1024 * 1024;

/// Where declarations come from.
#[derive(Clone, Debug)]
pub enum CorpusSource {
    Db(PathBuf),
    Jsonl(Vec<PathBuf>),
}

/// One declaration as both sources present it.
pub struct SourceRecord {
    pub decl_id: Option<i64>,
    pub module: String,
    pub name: String,
    pub kind: String,
    pub universe_count: u64,
    pub record: Value,
}

enum Stop {
    Refused(crate::outcome::RefusalReason),
    Err(EngineError),
}

impl From<EngineError> for Stop {
    fn from(e: EngineError) -> Self {
        if e.code == crate::infrastructure::memory_cap::REFUSAL_CODE || e.code == "tree-expansion-budget" {
            return Stop::Refused(crate::outcome::RefusalReason::new(e.code, e.detail));
        }
        Stop::Err(e)
    }
}

/// A shared record too large to view as trees is a refusal of the run (typed,
/// never a silent skip); a malformed table is a malformed record.
fn shared_stop(e: &shared_expr::SharedError, at: &str) -> EngineError {
    let r = e.refusal();
    let code = match e {
        shared_expr::SharedError::Budget { .. } => "tree-expansion-budget",
        shared_expr::SharedError::Malformed(_) => "malformed-record",
        shared_expr::SharedError::Deadline => "time-budget",
    };
    EngineError::new(code, format!("{at}: {}: {}", r.code, r.detail))
}

type Pass<'a> = &'a mut dyn FnMut(SourceRecord) -> Result<(), EngineError>;

/// Run every pass over the same corpus: for a database inside one read
/// snapshot; for JSONL files, each pass re-reads the files and the SHA-256 of
/// each file must be the same in every pass (else `input-changed-during-read`).
fn visit(source: &CorpusSource, passes: &mut [Pass<'_>]) -> Result<(), Stop> {
    match source {
        CorpusSource::Db(path) => {
            let store = CorpusStore::open_readonly(path)?;
            match store.check_existing_schema() {
                Ok(()) => {}
                Err(RefusalOrError::Refused(r)) => return Err(Stop::Refused(r)),
                Err(RefusalOrError::Err(e)) => return Err(Stop::Err(e)),
            }
            let _snapshot = store.begin_read()?;
            for f in passes.iter_mut() {
                store.for_each_active_record(|r| {
                    // Passes accumulate whole-corpus maps: stop cleanly at
                    // the soft line (audit and axiom-census run here too).
                    crate::infrastructure::memory_cap::guard("normal-forms scan (db)")?;
                    let universe_count = u64::try_from(r.universe_count).map_err(|_| {
                        EngineError::new(
                            "malformed-record",
                            format!("declaration {}: negative universe_count", r.decl_id),
                        )
                    })?;
                    f(SourceRecord {
                        decl_id: Some(r.decl_id),
                        module: r.module,
                        name: r.name,
                        kind: r.kind,
                        universe_count,
                        record: shared_expr::as_tree_record(r.record, shared_expr::DEFAULT_TREE_NODES)
                            .map_err(|e| shared_stop(&e, &format!("declaration {}", r.decl_id)))?,
                    })
                })?;
            }
            Ok(())
        }
        CorpusSource::Jsonl(files) => {
            let mut digests: Vec<String> = Vec::new();
            for (pass_ix, f) in passes.iter_mut().enumerate() {
            for (file_ix, file) in files.iter().enumerate() {
                let mut hasher = Sha256::new();
                let fh = std::fs::File::open(file).map_err(|e| {
                    EngineError::new("io", format!("{}: {e}", file.display()))
                })?;
                let mut reader = std::io::BufReader::new(fh);
                let mut buf = Vec::new();
                let mut line_no = 0usize;
                loop {
                    line_no += 1;
                    let read = read_bounded_line(&mut reader, &mut buf, Some(MAX_RECORD_BYTES))
                        .map_err(|e| EngineError::new("io", format!("{}: {e}", file.display())))?;
                    match read {
                        LineRead::Eof => break,
                        LineRead::TooLong(n) => {
                            return Err(Stop::Err(EngineError::new(
                                "malformed-record",
                                format!("{}:{line_no}: record of {n} bytes over bound", file.display()),
                            )))
                        }
                        LineRead::MemoryCap(_) => {
                            return Err(Stop::Refused(crate::outcome::RefusalReason::new(
                                crate::infrastructure::memory_cap::REFUSAL_CODE,
                                crate::infrastructure::memory_cap::refusal_detail(&format!(
                                    "{}:{line_no}",
                                    file.display()
                                )),
                            )))
                        }
                        LineRead::Line(()) => {}
                    }
                    crate::infrastructure::memory_cap::guard("normal-forms scan (jsonl)")?;
                    hasher.update(&buf);
                    hasher.update(b"\n");
                    let text = std::str::from_utf8(&buf).map_err(|_| {
                        EngineError::new("malformed-record", format!("{}:{line_no}: not UTF-8", file.display()))
                    })?;
                    if text.trim().is_empty() {
                        continue;
                    }
                    let record = parse_json_bounded(text, MAX_JSON_DEPTH).map_err(|e| {
                        EngineError::new(
                            "malformed-record",
                            format!("{}:{line_no}: {}", file.display(), e.detail),
                        )
                    })?;
                    // shared-dag/v1 (phase 10.1B): statement trees, proofs stay shared.
                    let record = shared_expr::as_tree_record(record, shared_expr::DEFAULT_TREE_NODES)
                        .map_err(|e| shared_stop(&e, &format!("{}:{line_no}", file.display())))?;
                    let name = record.get("name").and_then(Value::as_str).ok_or_else(|| {
                        EngineError::new("malformed-record", format!("{}:{line_no}: no name", file.display()))
                    })?;
                    let levels = record
                        .get("level_params")
                        .and_then(Value::as_array)
                        .map_or(0, |a| a.len() as u64);
                    f(SourceRecord {
                        decl_id: None,
                        module: record.get("module").and_then(Value::as_str).unwrap_or("").to_owned(),
                        name: name.to_owned(),
                        kind: record.get("kind").and_then(Value::as_str).unwrap_or("").to_owned(),
                        universe_count: levels,
                        record: record.clone(),
                    })?;
                }
                let digest = format!("{:x}", hasher.finalize());
                if pass_ix == 0 {
                    digests.push(digest);
                } else if digests[file_ix] != digest {
                    return Err(Stop::Err(EngineError::new(
                        "input-changed-during-read",
                        format!("{} changed between passes", file.display()),
                    )));
                }
            }
            }
            Ok(())
        }
    }
}

fn finish<T>(r: Result<T, Stop>) -> EngineResult<T> {
    match r {
        Ok(v) => Ok(MathematicalOutcome::Accepted(v)),
        Err(Stop::Refused(r)) => Ok(MathematicalOutcome::Refused(r)),
        Err(Stop::Err(e)) => Err(e),
    }
}

// ------------------------------------------------------------ normal forms

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NfMember {
    pub name: String,
    pub module: String,
    pub kind: String,
    pub decl_id: Option<i64>,
    pub binder_count: usize,
    pub conclusion_head: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NfCluster {
    pub key: String,
    pub relation: String,
    pub confidence: String,
    pub count: usize,
    pub distinct_modules: usize,
    pub distinct_type_keys: usize,
    pub distinct_l2a_keys: usize,
    pub members: Vec<NfMember>,
    pub members_truncated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NfRefusal {
    pub name: String,
    pub code: String,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClassEvidenceSummary {
    pub source: String,
    pub instances: usize,
    pub classes: usize,
    pub class_sample: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NormalFormsReport {
    pub schema: String,
    pub authority: String,
    pub l2a_version: String,
    pub l2b_version: String,
    pub declarations: usize,
    pub normalized: usize,
    pub refused: usize,
    pub refusal_counts: BTreeMap<String, usize>,
    pub refusal_sample: Vec<NfRefusal>,
    pub class_evidence: ClassEvidenceSummary,
    /// Clusters of statements with equal L2a keys (`min_cluster` or more).
    pub l2a_clusters: Vec<NfCluster>,
    pub l2a_clusters_total: usize,
    /// L2a clusters that join two or more distinct exact `type_key`s: what
    /// universe renaming and level algebra add over exact type equality.
    pub l2a_clusters_beyond_type_key: usize,
    /// L2b groups spanning two or more distinct L2a keys. Leads only.
    pub l2b_leads: Vec<NfCluster>,
    pub l2b_leads_total: usize,
}

struct Row {
    member: NfMember,
    l2a: String,
    l2b: String,
    tkey: String,
}

pub struct NormalFormsOptions {
    pub min_cluster: usize,
    pub limit: usize,
    pub member_limit: usize,
}

fn type_tree_of(rec: &Value) -> Option<&Value> {
    rec.get("type_tree").filter(|v| !v.is_null())
}

pub fn normal_forms(source: &CorpusSource, opts: &NormalFormsOptions) -> EngineResult<NormalFormsReport> {
    finish(normal_forms_inner(source, opts))
}

#[derive(Default)]
struct NfState {
    rows: Vec<Row>,
    declarations: usize,
    refusal_counts: BTreeMap<String, usize>,
    refusal_sample: Vec<NfRefusal>,
}

/// Key one declaration. Returns its L2a key and exact `type_key` when it is
/// normalized, `None` when it is refused (counted in `st`).
fn nf_observe(ev: &ClassEvidence, r: &SourceRecord, st: &mut NfState) -> Result<Option<(String, String)>, EngineError> {
    st.declarations += 1;
    let mut refuse = |code: &str, detail: String| {
        *st.refusal_counts.entry(code.to_owned()).or_default() += 1;
        if st.refusal_sample.len() < 20 {
            st.refusal_sample.push(NfRefusal {
                name: r.name.clone(),
                code: code.to_owned(),
                detail,
            });
        }
    };
    let Some(tt) = type_tree_of(&r.record) else {
        refuse("no-type-tree", "record has no type_tree".to_owned());
        return Ok(None);
    };
    let l2a = match l2a_normalize(tt, r.universe_count) {
        Ok(v) => v,
        Err(e) => {
            refuse(e.code, e.detail);
            return Ok(None);
        }
    };
    let tkey = type_key(r.universe_count as i64, tt)?;
    let akey = l2a.key()?;
    st.rows.push(Row {
        member: NfMember {
            name: r.name.clone(),
            module: r.module.clone(),
            kind: r.kind.clone(),
            decl_id: r.decl_id,
            binder_count: peel_pi(tt).1,
            conclusion_head: conclusion_head(tt),
        },
        l2a: akey.clone(),
        l2b: l2b_key(&l2a, ev)?,
        tkey: tkey.clone(),
    });
    Ok(Some((akey, tkey)))
}

fn normal_forms_inner(source: &CorpusSource, opts: &NormalFormsOptions) -> Result<NormalFormsReport, Stop> {
    // pass 1: class evidence from queried @[instance] records
    let ev = std::cell::RefCell::new(ClassEvidence::default());
    let mut pass1 = |r: SourceRecord| {
        ev.borrow_mut().observe(&r.record);
        Ok(())
    };
    // pass 2: keys
    let mut st = NfState::default();
    let mut pass2 = |r: SourceRecord| nf_observe(&ev.borrow(), &r, &mut st).map(|_| ());
    visit(source, &mut [&mut pass1, &mut pass2])?;
    Ok(nf_finish(st, ev.into_inner(), opts))
}

fn nf_finish(st: NfState, ev: ClassEvidence, opts: &NormalFormsOptions) -> NormalFormsReport {
    let NfState { rows, declarations, refusal_counts, refusal_sample } = st;
    let refused = refusal_counts.values().sum();

    let mut by_a: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    let mut by_b: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        by_a.entry(row.l2a.as_str()).or_default().push(i);
        by_b.entry(row.l2b.as_str()).or_default().push(i);
    }
    let build = |key: &str, ix: &[usize], relation: &str, confidence: &str| -> NfCluster {
        let modules: BTreeSet<&str> = ix.iter().map(|&i| rows[i].member.module.as_str()).collect();
        let tkeys: BTreeSet<&str> = ix.iter().map(|&i| rows[i].tkey.as_str()).collect();
        let akeys: BTreeSet<&str> = ix.iter().map(|&i| rows[i].l2a.as_str()).collect();
        NfCluster {
            key: key.to_owned(),
            relation: relation.to_owned(),
            confidence: confidence.to_owned(),
            count: ix.len(),
            distinct_modules: modules.len(),
            distinct_type_keys: tkeys.len(),
            distinct_l2a_keys: akeys.len(),
            members: ix.iter().take(opts.member_limit).map(|&i| rows[i].member.clone()).collect(),
            members_truncated: ix.len() > opts.member_limit,
        }
    };
    let min = opts.min_cluster.max(2);
    let mut a_clusters: Vec<NfCluster> = by_a
        .iter()
        .filter(|(_, ix)| ix.len() >= min)
        .map(|(k, ix)| {
            build(
                k,
                ix,
                "l2a-equal-statement",
                "normal-form: equal up to universe renaming and level algebra",
            )
        })
        .collect();
    let beyond = a_clusters.iter().filter(|c| c.distinct_type_keys > 1).count();
    let mut b_leads: Vec<NfCluster> = by_b
        .iter()
        .filter(|(_, ix)| ix.len() >= min)
        .map(|(k, ix)| build(k, ix, "l2b-syntactic-lead", L2B_CONFIDENCE))
        .filter(|c| c.distinct_l2a_keys > 1)
        .collect();
    let order = |a: &NfCluster, b: &NfCluster| b.count.cmp(&a.count).then_with(|| a.key.cmp(&b.key));
    a_clusters.sort_by(order);
    b_leads.sort_by(order);
    let a_total = a_clusters.len();
    let b_total = b_leads.len();
    a_clusters.truncate(opts.limit);
    b_leads.truncate(opts.limit);
    NormalFormsReport {
        schema: NORMAL_FORMS_SCHEMA.to_owned(),
        authority: "syntactic normal forms of export type trees; L2a key equality is a sufficient condition for statement equality up to universe renaming and level algebra (property-tested, not kernel-checked); L2b groups are leads that need Lean replay".to_owned(),
        l2a_version: L2A_VERSION.to_owned(),
        l2b_version: L2B_VERSION.to_owned(),
        declarations,
        normalized: rows.len(),
        refused,
        refusal_counts,
        refusal_sample,
        class_evidence: ClassEvidenceSummary {
            source: "export-ir-v2 attributes.instance with status queried; class = conclusion head of the instance type".to_owned(),
            instances: ev.instances.len(),
            classes: ev.classes.len(),
            class_sample: ev.classes.iter().take(20).cloned().collect(),
        },
        l2a_clusters: a_clusters,
        l2a_clusters_total: a_total,
        l2a_clusters_beyond_type_key: beyond,
        l2b_leads: b_leads,
        l2b_leads_total: b_total,
    }
}

// ------------------------------------------------------------ census

pub fn axiom_census(source: &CorpusSource, opts: &CensusOptions) -> EngineResult<CensusReport> {
    finish(axiom_census_inner(source, opts))
}

fn axiom_census_inner(source: &CorpusSource, opts: &CensusOptions) -> Result<CensusReport, Stop> {
    let mut inputs = Vec::new();
    let mut pass = |r: SourceRecord| {
        let input = CensusInput::from_record(&r.record, &r.module).ok_or_else(|| {
            EngineError::new("malformed-record", format!("{}: record has no name", r.name))
        })?;
        inputs.push(input);
        Ok(())
    };
    visit(source, &mut [&mut pass])?;
    Ok(run_census(&inputs, opts))
}

// ------------------------------------------------------------ audit scan

/// Everything `aleph-ir audit` needs, from one read of the corpus (one DB
/// snapshot, or JSONL files whose SHA-256 must not change between passes).
pub struct AuditScan {
    pub normal_forms: NormalFormsReport,
    pub census_inputs: Vec<CensusInput>,
    pub decls: Vec<crate::domain::audit::AuditDecl>,
}

pub fn audit_scan(source: &CorpusSource, opts: &NormalFormsOptions) -> EngineResult<AuditScan> {
    finish(audit_scan_inner(source, opts))
}

fn audit_scan_inner(source: &CorpusSource, opts: &NormalFormsOptions) -> Result<AuditScan, Stop> {
    let ev = std::cell::RefCell::new(ClassEvidence::default());
    let mut pass1 = |r: SourceRecord| {
        ev.borrow_mut().observe(&r.record);
        Ok(())
    };
    let mut st = NfState::default();
    let mut census_inputs = Vec::new();
    let mut decls = Vec::new();
    let mut pass2 = |r: SourceRecord| {
        let keys = nf_observe(&ev.borrow(), &r, &mut st)?;
        let input = CensusInput::from_record(&r.record, &r.module).ok_or_else(|| {
            EngineError::new("malformed-record", format!("{}: record has no name", r.name))
        })?;
        census_inputs.push(input);
        let (l2a, tkey) = match keys {
            Some((a, t)) => (Some(a), Some(t)),
            None => (None, None),
        };
        decls.push(crate::domain::audit::AuditDecl::from_record(
            &r.record, &r.module, &r.name, &r.kind, r.universe_count, l2a, tkey,
        ));
        Ok(())
    };
    visit(source, &mut [&mut pass1, &mut pass2])?;
    Ok(AuditScan {
        normal_forms: nf_finish(st, ev.into_inner(), opts),
        census_inputs,
        decls,
    })
}

/// Convenience for tests and callers holding paths.
pub fn jsonl_source(paths: &[&Path]) -> CorpusSource {
    CorpusSource::Jsonl(paths.iter().map(|p| p.to_path_buf()).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::io::Write;

    fn write_jsonl(dir: &Path, name: &str, rows: &[Value]) -> PathBuf {
        let p = dir.join(name);
        let mut f = std::fs::File::create(&p).unwrap();
        for r in rows {
            writeln!(f, "{r}").unwrap();
        }
        p
    }

    fn tmpdir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("alephir_nf_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn swapped_universe_theorems_cluster_at_l2a_not_at_type_key() {
        let d = tmpdir("swap");
        let a = json!({"module": "A", "name": "a", "kind": "theorem", "level_params": ["u", "v"],
            "type_tree": ["pi",0,["sort",["u",0]],["pi",0,["sort",["u",1]],["sort",["max",["u",0],["u",1]]]]]});
        let b = json!({"module": "B", "name": "b", "kind": "theorem", "level_params": ["v", "u"],
            "type_tree": ["pi",0,["sort",["u",1]],["pi",0,["sort",["u",0]],["sort",["max",["u",1],["u",0]]]]]});
        let fst = json!({"module": "C", "name": "f", "kind": "def", "level_params": [],
            "type_tree": ["proj",[null,"Prod"],0,["c",[null,"x"],[]]]});
        let snd = json!({"module": "C", "name": "g", "kind": "def", "level_params": [],
            "type_tree": ["proj",[null,"Prod"],1,["c",[null,"x"],[]]]});
        let bad = json!({"module": "C", "name": "h", "kind": "def", "level_params": [],
            "type_tree": ["sort",["invalid"]]});
        let p = write_jsonl(&d, "x.jsonl", &[a, b, fst, snd, bad]);
        let out = normal_forms(
            &jsonl_source(&[&p]),
            &NormalFormsOptions { min_cluster: 2, limit: 10, member_limit: 10 },
        )
        .unwrap();
        let MathematicalOutcome::Accepted(r) = out else { panic!() };
        assert_eq!(r.declarations, 5);
        assert_eq!(r.refused, 1);
        assert_eq!(r.refusal_counts["level-mvar"], 1);
        assert_eq!(r.l2a_clusters.len(), 1);
        assert_eq!(r.l2a_clusters[0].count, 2);
        assert_eq!(r.l2a_clusters[0].distinct_type_keys, 2);
        assert_eq!(r.l2a_clusters_beyond_type_key, 1);
        assert!(r.l2b_leads.is_empty());
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn census_from_jsonl_and_malformed_line_fails_closed() {
        let d = tmpdir("census");
        let rec = |n: &str, k: &str, deps: &[&str]| json!({"schema": "export-ir-v2", "name": n, "module": "M",
            "kind": k, "kind_status": "extracted", "safety": "safe", "deps_direct": deps,
            "deps_value_status": "complete", "axiom_census": {"transitive_status": "not-collected-scan-mode"}});
        let p = write_jsonl(&d, "c.jsonl", &[rec("sorryAx", "axiom", &[]), rec("t", "theorem", &["sorryAx"])]);
        let MathematicalOutcome::Accepted(r) = axiom_census(
            &jsonl_source(&[&p]),
            &CensusOptions { limit: 10, witness_max_nodes: 100 },
        )
        .unwrap() else { panic!() };
        assert_eq!(r.flagged_total, 2);
        let bad = d.join("bad.jsonl");
        std::fs::write(&bad, "{\"name\":\"x\"}\n{not json\n").unwrap();
        let err = axiom_census(&jsonl_source(&[&bad]), &CensusOptions { limit: 10, witness_max_nodes: 100 });
        assert!(matches!(err, Err(e) if e.code == "malformed-record"));
        let _ = std::fs::remove_dir_all(&d);
    }
}
