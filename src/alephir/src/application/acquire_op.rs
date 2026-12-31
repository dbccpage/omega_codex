//! `aleph-ir acquire` (ALEPHIR phase 10.1D): turn the duplicate evidence of an
//! `aleph-ir audit` run into acquisition records, without touching the corpus.
//!
//! Reads `audit.json` and the export shards it names; writes
//! - `relationships.jsonl`: one `aleph_ir.acquired-relationship/v1` record per
//!   representative-to-member edge of every duplicate cluster (a cluster of n
//!   members gives n - 1 edges, never all n (n - 1) / 2 pairs);
//! - `families.json`: one family per cluster with at least one verified edge,
//!   holding only the members verified against the representative in the one
//!   binding manifest of the run (no family spans two environments);
//! - `manifest.json`: inputs, hashes, counts, versions, license.
//!
//! Proofs and values are referenced by content address (`expr-merkle/v1`
//! hash of the shared table plus the shard SHA-256 and declaration name);
//! no proof is copied. A Merkle hash names a candidate only: identity of
//! expressions stays structural equality.
//!
//! AuthorityEffect: None.

use crate::domain::accounting::sha256_hex;
use crate::domain::acquisition::{
    self as acq, family_edge_counts, relation, state, ACQUISITION_MANIFEST_SCHEMA, FAMILY_SCHEMA, RELATIONSHIP_SCHEMA,
};
use crate::domain::shared_expr::SharedView;
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome, RefusalReason};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

pub struct AcquireArgs {
    pub audit_dir: PathBuf,
    pub out: PathBuf,
    pub source_revision: String,
    pub acquired_at: String,
    pub license_spdx: String,
    pub license_file: Option<PathBuf>,
    pub independent_check: Option<PathBuf>,
}

fn io(p: &Path, e: std::io::Error) -> EngineError {
    EngineError::new("io", format!("{}: {e}", p.display()))
}

fn file_sha256(p: &Path) -> EngineResult<String> {
    use sha2::{Digest, Sha256};
    let mut f = std::fs::File::open(p).map_err(|e| io(p, e))?;
    let mut h = Sha256::new();
    std::io::copy(&mut f, &mut h).map_err(|e| io(p, e))?;
    Ok(MathematicalOutcome::Accepted(h.finalize().iter().map(|b| format!("{b:02x}")).collect()))
}

fn sha(p: &Path) -> Result<String, EngineError> {
    match file_sha256(p)? {
        MathematicalOutcome::Accepted(s) => Ok(s),
        _ => Err(EngineError::new("io", "hash failed")),
    }
}

/// Facts about one declaration, read from its export record.
fn decl_facts(rec: &Map<String, Value>, shard: &str, shard_sha: &str) -> Value {
    let name = rec.get("name").cloned().unwrap_or(Value::Null);
    let kind = rec.get("kind").and_then(Value::as_str).unwrap_or("");
    let (statement_ref, body_ref, body_const, type_nodes) = match SharedView::of(rec) {
        Ok(v) => {
            let body = v.body_root.map(|b| v.merkle_sha256(b));
            // `abbrev X := Y`: a value that is one constant (applied to nothing)
            let bconst = v.body_root.and_then(|b| {
                let n = v.nodes.get(b)?.as_array()?;
                (n.first()?.as_str()? == "c").then(|| n.get(1).map(|x| Value::String(crate::domain::expr::ir_name_str(x)))).flatten()
            });
            (Some(v.merkle_sha256(v.type_root)), body, bconst, Some(v.tree_size(v.type_root)))
        }
        Err(_) => (None, None, None, None),
    };
    let body_key = if kind == "theorem" { "proof_ref" } else { "value_ref" };
    let mut f = json!({
        "name": name,
        "module": rec.get("module"),
        "kind": kind,
        "level_params": rec.get("level_params"),
        "decl_identity": crate::domain::audit::decl_identity(&Value::Object(rec.clone())),
        "statement_ref": statement_ref.map(|h| format!("expr-merkle/v1:{h}")),
        "statement_tree_nodes": type_nodes,
        "safety": rec.get("safety"),
        "deps_type": rec.get("deps_type"),
        "axiom_census": rec.get("axiom_census").map(|a| json!({
            "direct_axiom_deps": a.get("direct_axiom_deps"),
            "direct_axiom_deps_status": a.get("direct_axiom_deps_status"),
        })),
        "source": {"shard": shard, "shard_sha256": shard_sha, "decl_range": rec.get("decl_range"),
                   "olean": rec.get("source_file")},
        "export": {"schema": rec.get("schema"), "expr_encoding": rec.get("expr_encoding")},
    });
    f[body_key] = match body_ref {
        Some(h) => json!({"address": format!("expr-merkle/v1:{h}"), "shard_sha256": shard_sha, "name": rec.get("name")}),
        None => Value::Null,
    };
    if let Some(c) = body_const {
        f["value_is_constant"] = c;
    }
    f
}

/// Kernel check rows of an independent checker (`KSAME a b key=value ...`).
fn read_independent(p: &Path) -> Result<BTreeMap<(String, String), Value>, EngineError> {
    let text = std::fs::read_to_string(p).map_err(|e| io(p, e))?;
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let mut it = line.split_whitespace();
        let (Some(verdict), Some(a), Some(b)) = (it.next(), it.next(), it.next()) else { continue };
        let mut row = json!({"verdict": verdict});
        for kv in it {
            if let Some((k, v)) = kv.split_once('=') {
                row[k] = Value::String(v.to_owned());
            }
        }
        out.insert((a.to_owned(), b.to_owned()), row);
    }
    Ok(out)
}

/// Lean source digests of the audited snapshot: the audit's sync store,
/// accepted only when its state digest is the one the audit recorded (the
/// digest covers every source file's SHA-256). Module -> (path, sha256),
/// plus how the binding was established or why it was not.
fn audited_sources(audit_dir: &Path, generation: &Value) -> (BTreeMap<String, (String, String)>, String) {
    let db = audit_dir.join("sync.sqlite");
    if !db.exists() {
        return (BTreeMap::new(), "unbound: the audit directory has no sync.sqlite".into());
    }
    let store = match crate::infrastructure::sync_store::SyncStore::open(&db) {
        Ok(s) => s,
        Err(e) => return (BTreeMap::new(), format!("unbound: sync store unreadable: {}", e.detail)),
    };
    match store.state_digest() {
        Ok(d) if generation.as_str() == Some(d.as_str()) => {}
        Ok(_) => return (BTreeMap::new(), "unbound: sync store state differs from the audit's sync_state_digest".into()),
        Err(e) => return (BTreeMap::new(), format!("unbound: {}", e.detail)),
    }
    match store.lean_sources() {
        Ok(rows) => (
            rows.into_iter().map(|(p, m, h)| (m, (p, h))).collect(),
            "bound: sync store state digest equals the audit's sync_state_digest".into(),
        ),
        Err(e) => (BTreeMap::new(), format!("unbound: {}", e.detail)),
    }
}

fn unify(pair: &(String, String), m: &BTreeMap<(String, String), Value>) -> Option<Value> {
    m.get(pair).or_else(|| m.get(&(pair.1.clone(), pair.0.clone()))).cloned()
}

pub fn run_acquire(a: &AcquireArgs) -> EngineResult<Value> {
    let audit_path = a.audit_dir.join("audit.json");
    let audit_sha = sha(&audit_path)?;
    let audit: Value = crate::infrastructure::jsonl::parse_json_bounded(
        &std::fs::read_to_string(&audit_path).map_err(|e| io(&audit_path, e))?,
        crate::infrastructure::jsonl::MAX_JSON_DEPTH,
    )?;
    let Some(clusters) = audit.get("clusters").and_then(Value::as_array) else {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new("malformed-audit", "audit.json has no clusters")));
    };
    if audit.get("clusters_total").and_then(Value::as_u64) != Some(clusters.len() as u64) {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "partial-cluster-list",
            "audit.json lists fewer clusters than clusters_total: rerun the audit with a larger --cluster-limit",
        )));
    }
    let replay = audit.get("replay").cloned().unwrap_or(Value::Null);
    let binding = replay.get("binding").cloned().unwrap_or(Value::Null);
    // Per pair: the audit binds a pair when the environment is clean
    // (status "bound" or "partly-bound") and neither closure has a mismatch;
    // a partly bound run still promotes the pairs it bound.
    let env_bound = matches!(binding.get("status").and_then(Value::as_str), Some("bound" | "partly-bound"));
    let closure_bad: BTreeSet<String> = binding
        .get("closures")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter(|c| c.get("mismatches").and_then(Value::as_array).is_some_and(|m| !m.is_empty()))
        .filter_map(|c| c.get("name").and_then(Value::as_str).map(str::to_owned))
        .collect();
    let independent = match &a.independent_check {
        Some(p) => Some((read_independent(p)?, sha(p)?, p.display().to_string())),
        None => None,
    };

    // 1. declaration facts for every cluster member, streamed from the shards
    let mut want: BTreeSet<String> = BTreeSet::new();
    for c in clusters {
        for m in c.get("members").and_then(Value::as_array).into_iter().flatten() {
            if let Some(s) = m.as_str() {
                want.insert(s.to_owned());
            }
        }
    }
    let mut facts: BTreeMap<String, Value> = BTreeMap::new();
    let mut shard_hashes = Vec::new();
    for inp in audit.get("inputs").and_then(Value::as_array).into_iter().flatten() {
        let Some(path) = inp.get("path").and_then(Value::as_str) else { continue };
        let p = PathBuf::from(path);
        let s = sha(&p)?;
        if inp.get("sha256").and_then(Value::as_str) != Some(s.as_str()) {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "input-changed",
                format!("{path}: SHA-256 differs from the one the audit recorded"),
            )));
        }
        shard_hashes.push(json!({"path": path, "sha256": s}));
        let mut r = BufReader::new(std::fs::File::open(&p).map_err(|e| io(&p, e))?);
        let mut buf = Vec::new();
        loop {
            buf.clear();
            let n = r.read_until(b'\n', &mut buf).map_err(|e| io(&p, e))?;
            if n == 0 {
                break;
            }
            if buf.iter().all(u8::is_ascii_whitespace) {
                continue;
            }
            crate::infrastructure::memory_cap::admit_bytes("acquire", n as u64, 40)?;
            let v = crate::infrastructure::jsonl::parse_json_bounded(
                &String::from_utf8_lossy(&buf),
                crate::infrastructure::jsonl::MAX_JSON_DEPTH,
            )?;
            let Some(obj) = v.as_object() else { continue };
            let Some(name) = obj.get("name").and_then(Value::as_str) else { continue };
            if want.contains(name) && !facts.contains_key(name) {
                facts.insert(name.to_owned(), decl_facts(obj, path, &s));
            }
        }
    }
    let missing: Vec<&String> = want.iter().filter(|n| !facts.contains_key(*n)).collect();
    if !missing.is_empty() {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "member-not-in-export",
            format!("{} cluster members have no export record, first {}", missing.len(), missing[0]),
        )));
    }

    // Bind every member to the audited source bytes of its module (the
    // dataset quotes source only when the file still has these bytes).
    let generation_v = audit.pointer("/project/sync_state_digest").cloned().unwrap_or(Value::Null);
    let (sources, source_binding) = audited_sources(&a.audit_dir, &generation_v);
    for f in facts.values_mut() {
        let hit = f["module"].as_str().and_then(|m| sources.get(m));
        f["source"]["lean_file"] = hit.map_or(Value::Null, |(p, _)| json!(p));
        f["source"]["lean_sha256"] = hit.map_or(Value::Null, |(_, h)| json!(h));
    }

    // Content addresses come from the shared node table. A tree record has no
    // statement or proof reference, and two missing references must never
    // read as one statement: refuse that encoding instead of labelling it.
    let unaddressed: Vec<&String> = facts.iter().filter(|(_, f)| !f["statement_ref"].is_string()).map(|(n, _)| n).collect();
    if !unaddressed.is_empty() {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "expr-encoding-unsupported",
            format!(
                "{} cluster members have no expression reference (tree-encoded export), first {}: export with --shared-exprs",
                unaddressed.len(),
                unaddressed[0]
            ),
        )));
    }

    // 2. one relationship per representative -> member edge
    let license_sha = match &a.license_file {
        Some(p) => Some(sha(p)?),
        None => None,
    };
    let env = json!({
        "toolchain": replay.pointer("/verifier_summary/toolchain"),
        "env_digest": replay.pointer("/verifier_summary/env_digest"),
        "env_fingerprint_kind": replay.pointer("/verifier_summary/env_fingerprint_kind"),
        "binding_manifest_sha256": binding.get("manifest_sha256"),
        "binding_status": binding.get("status"),
        "imports": replay.get("imports"),
        "axiom_policy": replay.get("axiom_policy"),
        "request_nonce": replay.pointer("/request/nonce"),
        "verifier_sha256": replay.pointer("/request/verifier_sha256"),
    });
    let generation = audit.pointer("/project/sync_state_digest").cloned().unwrap_or(Value::Null);
    std::fs::create_dir_all(&a.out).map_err(|e| io(&a.out, e))?;
    let rel_path = a.out.join("relationships.jsonl");
    let mut w = std::io::BufWriter::new(std::fs::File::create(&rel_path).map_err(|e| io(&rel_path, e))?);
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut state_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut families = Vec::new();
    let (mut edges_total, mut pairs_total) = (0usize, 0usize);
    let mut independent_agree = 0usize;
    let mut same_name_skipped = 0usize;
    for c in clusters {
        let class = c.get("class").and_then(Value::as_str).unwrap_or("");
        let key = c.get("key").and_then(Value::as_str).unwrap_or("");
        let rep = c.get("representative").and_then(Value::as_str).unwrap_or("");
        let members: Vec<&str> = c.get("members").and_then(Value::as_array).into_iter().flatten().filter_map(Value::as_str).collect();
        let distinct: BTreeSet<&str> = members.iter().copied().collect();
        if distinct.len() < members.len() {
            // one name realized in two modules (Lean's on-demand equation and
            // congruence lemmas): the export cannot tell the two apart by name
            same_name_skipped += members.len() - distinct.len();
        }
        let (e, p) = family_edge_counts(distinct.len());
        edges_total += e;
        pairs_total += p;
        let verdicts: BTreeMap<(String, String), &Value> = c
            .get("verdicts")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|v| Some(((v.get("left")?.as_str()?.to_owned(), v.get("right")?.as_str()?.to_owned()), v)))
            .collect();
        let mut verified_members = vec![rep.to_owned()];
        let mut emitted: BTreeSet<&str> = BTreeSet::new();
        for &m in members.iter().filter(|&&m| m != rep) {
            if !emitted.insert(m) {
                continue;
            }
            let pair = (rep.to_owned(), m.to_owned());
            let v = verdicts.get(&pair).copied();
            let (lf, rf) = (&facts[rep], &facts[m]);
            let bound = env_bound && !closure_bad.contains(rep) && !closure_bad.contains(m);
            let (vclass, promoted) = match v {
                Some(v) => (v.get("class").and_then(Value::as_str).unwrap_or("unresolved"), v.get("promoted").and_then(Value::as_bool).unwrap_or(false)),
                None => ("not-replayed", false),
            };
            let (mut rel, mut st) = acq::relation_of(vclass, promoted, bound);
            // a definition whose value is the other member is a compatibility
            // presentation; the relation names that, the evidence stays as checked
            let alias = [(lf, m), (rf, rep)].iter().any(|(f, other)| f.get("value_is_constant").and_then(Value::as_str) == Some(*other));
            if alias {
                rel = relation::COMPATIBILITY_ALIAS;
            } else if rel == relation::DEFINITIONALLY_EQUIVALENT_TYPE
                && lf["statement_ref"].is_string()
                && lf["statement_ref"] == rf["statement_ref"]
                && lf["level_params"] == rf["level_params"]
            {
                rel = relation::EXACT_STATEMENT;
            }
            if v.is_none() && class != "cross-module-theorem" && class != "same-module-theorem" {
                st = state::SEARCH_ONLY;
            }
            if st == state::VERIFIED_RELATIONSHIP && vclass == "kernel-definitional" {
                verified_members.push(m.to_owned());
            }
            let indep = independent.as_ref().and_then(|(rows, s, path)| {
                unify(&pair, rows).map(|row| json!({
                    "method": "independent Lean checker: Kernel.isDefEq on the two types with positional universe levels, structural equality, collectAxioms",
                    "file": path, "file_sha256": s, "row": row,
                    "agrees": row.get("verdict").and_then(Value::as_str) == Some("KSAME"),
                }))
            });
            if indep.as_ref().is_some_and(|i| i["agrees"] == json!(true)) && st == state::VERIFIED_RELATIONSHIP {
                independent_agree += 1;
            }
            let id = sha256_hex(
                format!(
                    "{RELATIONSHIP_SCHEMA}\u{0}{}\u{0}{}\u{0}{}\u{0}{}\u{0}{}\u{0}{}\u{0}{rel}\u{0}{}",
                    lf["name"], lf["module"], lf["decl_identity"], rf["name"], rf["module"], rf["decl_identity"], env["binding_manifest_sha256"]
                )
                    .as_bytes(),
            );
            let rec = json!({
                "schema": RELATIONSHIP_SCHEMA,
                "authority_effect": crate::outcome::AUTHORITY_EFFECT,
                "relationship_id": id,
                "relation": rel,
                "admission_state": st,
                "left": lf, "right": rf,
                "source_revision": a.source_revision,
                "corpus_generation": generation,
                "normalization": {"statement_key": crate::domain::normalize::L2A_VERSION,
                                  "export": "export-ir-v2", "expr_encoding": crate::domain::shared_expr::SHARED_ENCODING,
                                  "content_address": "expr-merkle/v1",
                                  "exporter_sha256": audit.pointer("/project/exporter_sha256")},
                "discovery": {"method": "equal l2a statement key (structural lead)", "key": key,
                              "cluster_class": class, "cluster_size": members.len(), "representative": rep},
                "dependency_closure": {"bound": bound, "binding_detail": binding.get("detail"),
                                       "scope": binding.get("scope"),
                                       "closures": binding.get("closures").and_then(Value::as_array).map(|cs| cs.iter()
                                            .filter(|x| x.get("name").and_then(Value::as_str).is_some_and(|n| n == rep || n == m)).cloned().collect::<Vec<_>>())},
                "verification": match v {
                    Some(v) => json!({"method": "aleph-ir audit --verify-top: declaration-wide rfl replayed by the bound Lean verifier",
                                      "result": vclass, "promoted": promoted, "reason": v.get("reason"),
                                      "axioms": v.get("axioms"), "environment": env,
                                      "receipt": {"audit_json_sha256": audit_sha, "row_index": v.get("row_index")}}),
                    None => json!({"method": null, "result": "not-replayed", "environment": null, "receipt": null}),
                },
                "independent_check": indep,
                "provenance": {"audit_dossier": audit_path.display().to_string(), "audit_dossier_sha256": audit_sha,
                               "project_root": audit.pointer("/project/root")},
                "license": {"spdx": a.license_spdx, "file_sha256": license_sha},
                "acquired_at": a.acquired_at,
                "training_eligibility": "decided by aleph-ir dataset (admission policy), not here",
                "revocation": {"revoked": false, "superseded_by": null},
            });
            *counts.entry(rel.to_owned()).or_default() += 1;
            *state_counts.entry(st.to_owned()).or_default() += 1;
            serde_json::to_writer(&mut w, &rec).map_err(|e| EngineError::new("io", e.to_string()))?;
            w.write_all(b"\n").map_err(|e| io(&rel_path, e))?;
        }
        if verified_members.len() >= 2 {
            let mut ms = verified_members.clone();
            ms.sort();
            let fid = sha256_hex(format!("{FAMILY_SCHEMA}\u{0}{}\u{0}{}", env["binding_manifest_sha256"], ms.join("\u{0}")).as_bytes());
            families.push(json!({
                "schema": FAMILY_SCHEMA, "family_id": fid, "representative": rep, "members": ms,
                "cluster_class": class, "statement_key": key,
                "verified_edges": verified_members.len() - 1,
                "pairs_not_generated": family_edge_counts(verified_members.len()).1 - (verified_members.len() - 1),
                "binding_manifest_sha256": env["binding_manifest_sha256"],
                "transitivity": "every member is verified against the representative (kernel definitional equality of types) in the one binding manifest named here; member-to-member equality follows from symmetry and transitivity of definitional equality in that environment and is derived, not separately replayed",
                "excluded_members": members.iter().filter(|m| !verified_members.iter().any(|v| v == *m)).collect::<Vec<_>>(),
            }));
        }
    }
    w.flush().map_err(|e| io(&rel_path, e))?;
    drop(w);
    let fam_path = a.out.join("families.json");
    std::fs::write(&fam_path, serde_json::to_vec_pretty(&families).unwrap_or_default()).map_err(|e| io(&fam_path, e))?;
    let manifest = json!({
        "schema": ACQUISITION_MANIFEST_SCHEMA,
        "authority_effect": crate::outcome::AUTHORITY_EFFECT,
        "source_revision": a.source_revision,
        "corpus_generation": generation,
        "acquired_at": a.acquired_at,
        "inputs": {"audit_json": audit_path.display().to_string(), "audit_json_sha256": audit_sha, "shards": shard_hashes.len(),
                   "independent_check": independent.as_ref().map(|(_, s, p)| json!({"path": p, "sha256": s}))},
        "outputs": {"relationships_jsonl_sha256": sha(&rel_path)?, "families_json_sha256": sha(&fam_path)?},
        "clusters": clusters.len(),
        "declarations": facts.len(),
        "relationships": counts.values().sum::<usize>(),
        "relation_counts": counts,
        "admission_state_counts": state_counts,
        "families": families.len(),
        "family_members": families.iter().map(|f| f["members"].as_array().map_or(0, Vec::len)).sum::<usize>(),
        "edges_representative_based": edges_total,
        "pairs_all_against_all": pairs_total,
        "verified_with_independent_agreement": independent_agree,
        "same_name_members_skipped": same_name_skipped,
        "source_binding": source_binding,
        "reserved_relations_not_emitted": relation::RESERVED,
        "license": {"spdx": a.license_spdx, "file_sha256": license_sha},
        "non_claims": [
            "a relationship is not its evidence: verification names the check that supports it",
            "a verified relationship is not a training example; admission is decided by aleph-ir dataset",
            "expr-merkle/v1 addresses name candidates; identity is structural equality",
            "no declaration was deleted or rewritten",
        ],
    });
    let man_path = a.out.join("manifest.json");
    std::fs::write(&man_path, serde_json::to_vec_pretty(&manifest).unwrap_or_default()).map_err(|e| io(&man_path, e))?;
    Ok(MathematicalOutcome::Accepted(manifest))
}
