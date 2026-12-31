//! `aleph-ir dataset` (ALEPHIR phase 10.1E): training-task views generated
//! from one acquisition (the output of `aleph-ir acquire`), never from the
//! corpus directly and never kept as separate copies of the evidence.
//!
//! Every task record carries an admission state and the checks it failed.
//! Splits are assigned per leakage group (family, statement content address,
//! normalized statement key, alias target), so every member of a known family
//! lands in one split. That controls known leakage only.
//!
//! Views: `sft.jsonl`, `retrieval.jsonl`, `ranking.jsonl`, `preference.jsonl`,
//! `verification.jsonl`; `manifest.json` records versions, policies, counts,
//! hashes, exclusions and the reason a view or task family is empty.
//!
//! AuthorityEffect: None.

use crate::domain::acquisition::{
    admit, axioms_standard, leakage_groups, split_of, state, AdmissionFacts, LeakKeys, ADMISSION_POLICY,
    DATASET_MANIFEST_SCHEMA,
};
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome, RefusalReason};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};

pub const DATASET_VERSION: &str = "aleph_ir.dataset/v1";
pub const ALLOWED_LICENSES: [&str; 4] = ["Apache-2.0", "MIT", "BSD-3-Clause", "CC-BY-4.0"];

pub struct DatasetArgs {
    pub acquisition: PathBuf,
    pub out: PathBuf,
    pub split_seed: String,
    pub source_root: Option<PathBuf>,
    pub revocations: Option<PathBuf>,
    pub obstructions: Option<PathBuf>,
}

fn io(p: &Path, e: std::io::Error) -> EngineError {
    EngineError::new("io", format!("{}: {e}", p.display()))
}

fn sha_file(p: &Path) -> Result<String, EngineError> {
    use sha2::{Digest, Sha256};
    let mut f = std::fs::File::open(p).map_err(|e| io(p, e))?;
    let mut h = Sha256::new();
    std::io::copy(&mut f, &mut h).map_err(|e| io(p, e))?;
    Ok(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

fn read_json(p: &Path) -> Result<Value, EngineError> {
    crate::infrastructure::jsonl::parse_json_bounded(
        &std::fs::read_to_string(p).map_err(|e| io(p, e))?,
        crate::infrastructure::jsonl::MAX_JSON_DEPTH,
    )
}

/// Source text of a declaration, cut at its first `:=` (a source excerpt,
/// not the kernel statement), read only from bytes equal to the audited
/// snapshot: the file under `root` must hash to the `lean_sha256` the
/// acquisition bound from the audit's sync store. Otherwise the excerpt is
/// omitted with its reason (`Err`), never quoted from other bytes.
fn statement_excerpt(root: Option<&Path>, fact: &Value) -> Result<Value, &'static str> {
    let root = root.ok_or("no --source-root")?;
    let rel = fact.pointer("/source/lean_file").and_then(Value::as_str).ok_or("no audited source binding")?;
    let want = fact.pointer("/source/lean_sha256").and_then(Value::as_str).ok_or("no audited source binding")?;
    let path = root.join(rel);
    let bytes = std::fs::read(&path).map_err(|_| "source file unreadable")?;
    let got = crate::domain::accounting::sha256_hex(&bytes);
    if got != want {
        return Err("source differs from the audited snapshot");
    }
    let text = String::from_utf8(bytes).map_err(|_| "source is not UTF-8")?;
    let r = fact.pointer("/source/decl_range").ok_or("no declaration range")?;
    let (s, e) = match (r.get("start_line").and_then(Value::as_u64), r.get("end_line").and_then(Value::as_u64)) {
        (Some(s), Some(e)) => (s as usize, e as usize),
        _ => return Err("no declaration range"),
    };
    let lines: Vec<&str> = text.lines().collect();
    if s == 0 || e > lines.len() || s > e {
        return Err("declaration range outside the audited source");
    }
    let decl = lines[s - 1..e].join("\n");
    let (stmt, cut) = match decl.find(":=") {
        Some(i) => (decl[..i].trim_end().to_owned(), true),
        None => (decl.clone(), false),
    };
    Ok(json!({"text": stmt, "cut_at_first_assign": cut, "source_file": rel,
              "source_sha256": got, "bound_to": "audited sync-store digest",
              "method": "source span up to the first ':=' (an excerpt, not kernel-checked)"}))
}

fn excerpt_json(root: Option<&Path>, fact: &Value) -> Value {
    statement_excerpt(root, fact).unwrap_or_else(|why| json!({"omitted": why}))
}

fn write_jsonl(path: &Path, rows: &[Value]) -> Result<String, EngineError> {
    let mut w = std::io::BufWriter::new(std::fs::File::create(path).map_err(|e| io(path, e))?);
    for r in rows {
        serde_json::to_writer(&mut w, r).map_err(|e| EngineError::new("io", e.to_string()))?;
        w.write_all(b"\n").map_err(|e| io(path, e))?;
    }
    w.flush().map_err(|e| io(path, e))?;
    drop(w);
    sha_file(path)
}

pub fn run_dataset(a: &DatasetArgs) -> EngineResult<Value> {
    let man_path = a.acquisition.join("manifest.json");
    let rel_path = a.acquisition.join("relationships.jsonl");
    let fam_path = a.acquisition.join("families.json");
    let acq_manifest = read_json(&man_path)?;
    for (p, key) in [(&rel_path, "relationships_jsonl_sha256"), (&fam_path, "families_json_sha256")] {
        if acq_manifest.pointer(&format!("/outputs/{key}")).and_then(Value::as_str) != Some(sha_file(p)?.as_str()) {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "acquisition-changed",
                format!("{} does not match the acquisition manifest", p.display()),
            )));
        }
    }
    // never overwrite a published dataset silently
    let out_manifest = a.out.join("manifest.json");
    let out_nonempty = std::fs::read_dir(&a.out).is_ok_and(|mut d| d.next().is_some());
    if out_manifest.exists() || out_nonempty {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "dataset-exists",
            format!("{} already holds a dataset; write a new version to a new directory", a.out.display()),
        )));
    }
    let rels: Vec<Value> = std::fs::read_to_string(&rel_path)
        .map_err(|e| io(&rel_path, e))?
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| crate::infrastructure::jsonl::parse_json_bounded(l, crate::infrastructure::jsonl::MAX_JSON_DEPTH))
        .collect::<Result<_, _>>()?;
    let families: Vec<Value> = read_json(&fam_path)?.as_array().cloned().unwrap_or_default();
    let revoked: BTreeSet<String> = match &a.revocations {
        Some(p) => std::fs::read_to_string(p).map_err(|e| io(p, e))?.lines().map(|l| l.trim().to_owned()).filter(|l| !l.is_empty()).collect(),
        None => BTreeSet::new(),
    };
    let audit_sha = acq_manifest.pointer("/inputs/audit_json_sha256").cloned().unwrap_or(Value::Null);
    let generation = acq_manifest.get("corpus_generation").cloned().unwrap_or(Value::Null);

    // 1. leakage groups over every declaration in the evidence
    let mut fam_of: BTreeMap<String, String> = BTreeMap::new();
    for f in &families {
        let fid = f["family_id"].as_str().unwrap_or("").to_owned();
        for m in f["members"].as_array().into_iter().flatten().filter_map(Value::as_str) {
            fam_of.insert(m.to_owned(), fid.clone());
        }
    }
    let mut facts: BTreeMap<String, &Value> = BTreeMap::new();
    let mut key_of: BTreeMap<String, String> = BTreeMap::new();
    for r in &rels {
        let key = r.pointer("/discovery/key").and_then(Value::as_str).unwrap_or("").to_owned();
        for side in ["left", "right"] {
            let n = r[side]["name"].as_str().unwrap_or("").to_owned();
            key_of.insert(n.clone(), key.clone());
            facts.insert(n, &r[side]);
        }
    }
    let empty = String::new();
    let items: Vec<LeakKeys<'_>> = facts
        .iter()
        .map(|(n, f)| LeakKeys {
            name: n,
            family: fam_of.get(n).map(String::as_str),
            type_sha256: f["statement_ref"].as_str().unwrap_or(&empty),
            l2a_key: key_of.get(n).map(String::as_str),
        })
        .collect();
    let group = leakage_groups(&items);
    let split = |n: &str| -> &'static str { split_of(&a.split_seed, group.get(n).map_or(n, String::as_str)) };

    // 2. admission of one task record from its supporting relationships
    let admit_rec = |rs: &[&Value], decls: &[&str], target_checked: bool| -> (String, Vec<String>, AdmissionFacts) {
        let splits: BTreeSet<&str> = decls.iter().map(|d| split(d)).collect();
        let f = AdmissionFacts {
            relationship_state: if rs.iter().all(|r| r["admission_state"] == state::VERIFIED_RELATIONSHIP) {
                state::VERIFIED_RELATIONSHIP.into()
            } else {
                rs.iter().find(|r| r["admission_state"] != state::VERIFIED_RELATIONSHIP).map_or(String::new(), |r| r["admission_state"].as_str().unwrap_or("").to_owned())
            },
            task_target_checked: target_checked,
            provenance_complete: rs.iter().all(|r| r.pointer("/provenance/audit_dossier_sha256").is_some_and(Value::is_string)
                && r.pointer("/left/source/shard_sha256").is_some_and(Value::is_string)
                && r.pointer("/right/source/shard_sha256").is_some_and(Value::is_string)),
            license_allowed: rs.iter().all(|r| r.pointer("/license/spdx").and_then(Value::as_str).is_some_and(|s| ALLOWED_LICENSES.contains(&s))),
            axioms_standard: rs.iter().all(|r| {
                let ax: Vec<String> = r.pointer("/verification/axioms").and_then(Value::as_array).into_iter().flatten().filter_map(|x| x.as_str().map(str::to_owned)).collect();
                axioms_standard(&ax)
            }),
            environment_bound: rs.iter().all(|r| r.pointer("/dependency_closure/bound") == Some(&json!(true))),
            split_assigned: !splits.is_empty(),
            leakage_free: splits.len() == 1,
            dependencies_available: rs.iter().all(|r| r.pointer("/dependency_closure/closures").and_then(Value::as_array)
                .is_some_and(|cs| cs.iter().all(|c| c["mismatches"].as_array().is_some_and(Vec::is_empty)))),
            evidence_fresh: rs.iter().all(|r| r.pointer("/verification/receipt/audit_json_sha256") == Some(&audit_sha)
                && r.get("corpus_generation") == Some(&generation)),
            revoked: rs.iter().any(|r| r["relationship_id"].as_str().is_some_and(|id| revoked.contains(id))),
        };
        let (st, failed) = admit(&f);
        (st.to_owned(), failed.into_iter().map(str::to_owned).collect(), f)
    };

    let mut tasks: Vec<Value> = Vec::new();
    // Task A: one record per member of a theorem family: which existing theorem is this?
    // Task G: one record per family: canonical owner, verified reuse, kept distinctions.
    for f in &families {
        let class = f["cluster_class"].as_str().unwrap_or("");
        if !class.ends_with("-theorem") {
            continue;
        }
        let rep = f["representative"].as_str().unwrap_or("");
        let members: Vec<&str> = f["members"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
        let edges: Vec<&Value> = rels
            .iter()
            .filter(|r| r["left"]["name"] == json!(rep) && members.iter().any(|m| r["right"]["name"] == json!(m)))
            .collect();
        // Task A asks for an existing theorem: both endpoints must be theorems
        // (a definition sharing the type is a presentation, kept in task G).
        for e in edges.iter().filter(|e| e["left"]["kind"] == json!("theorem") && e["right"]["kind"] == json!("theorem")) {
            let m = e["right"]["name"].as_str().unwrap_or("");
            let (st, failed, _) = admit_rec(&[e], &[rep, m], e["verification"]["result"] == json!("kernel-definitional"));
            tasks.push(json!({
                "task": "A-existing-theorem-recognition",
                "record_id": crate::domain::accounting::sha256_hex(format!("A\u{0}{}", e["relationship_id"]).as_bytes()),
                "split": split(m), "group": group.get(m),
                "admission_state": st, "failed_checks": failed,
                "input": {"statement": {"name": m, "module": e["right"]["module"], "statement_ref": e["right"]["statement_ref"],
                                        "level_params": e["right"]["level_params"],
                                        "excerpt": excerpt_json(a.source_root.as_deref(), &e["right"])},
                          "environment": {"binding_manifest_sha256": e.pointer("/verification/environment/binding_manifest_sha256"),
                                          "toolchain": e.pointer("/verification/environment/toolchain"),
                                          "imports": e.pointer("/verification/environment/imports")},
                          "candidates": [{"name": rep, "module": e["left"]["module"], "statement_ref": e["left"]["statement_ref"]}]},
                "target": {"existing": rep, "relation": e["relation"], "relationship_id": e["relationship_id"],
                           "verification": e["verification"]["result"]},
                "evidence": [e["relationship_id"]],
            }));
        }
        let ids: Vec<&Value> = edges.iter().map(|e| &e["relationship_id"]).collect();
        let (st, failed, _) = admit_rec(&edges, &members, edges.len() + 1 == members.len());
        let distinctions: Vec<Value> = edges
            .iter()
            .map(|e| json!({"member": e["right"]["name"], "module": e["right"]["module"], "kind": e["right"]["kind"],
                             "relation": e["relation"], "generated": crate::domain::audit::is_generated_name(e["right"]["name"].as_str().unwrap_or(""))}))
            .collect();
        tasks.push(json!({
            "task": "G-mathematical-consolidation",
            "record_id": crate::domain::accounting::sha256_hex(format!("G\u{0}{}", f["family_id"]).as_bytes()),
            "split": split(rep), "group": group.get(rep),
            "admission_state": st, "failed_checks": failed,
            "input": {"presentations": members.iter().map(|m| json!({"name": m, "module": facts.get(*m).map(|f| &f["module"]),
                                                                     "excerpt": facts.get(*m).map_or(json!({"omitted": "no declaration facts"}), |f| excerpt_json(a.source_root.as_deref(), f))})).collect::<Vec<_>>()},
            "target": {"canonical_owner": rep, "verified_reuse": ids, "preserved_distinctions": distinctions,
                       "removal": "not licensed: no dependency and interface evidence for removal was produced (no trim certificate)"},
            "evidence": ids,
        }));
    }
    // Task H: failed operations with their actual evidence, when given.
    let mut h_count = 0usize;
    let license_ok = acq_manifest.pointer("/license/spdx").and_then(Value::as_str).is_some_and(|s| ALLOWED_LICENSES.contains(&s));
    if let Some(p) = &a.obstructions {
        for line in std::fs::read_to_string(p).map_err(|e| io(p, e))?.lines().filter(|l| !l.trim().is_empty()) {
            let o = crate::infrastructure::jsonl::parse_json_bounded(line, crate::infrastructure::jsonl::MAX_JSON_DEPTH)?;
            let op = o["operation"].as_str().unwrap_or("").to_owned();
            let category = o["category"].as_str().unwrap_or("");
            // The obstruction counts as observed only when its log is present
            // and still hashes to the recorded digest (path as written, else
            // next to the obstructions file); it is fresh only when it was
            // observed on the acquisition's source revision.
            let log_path = o.pointer("/evidence/log").and_then(Value::as_str).and_then(|l| {
                let want = o.pointer("/evidence/sha256").and_then(Value::as_str);
                [PathBuf::from(l), p.parent().unwrap_or(Path::new(".")).join(l)]
                    .into_iter()
                    .find(|c| c.is_file() && sha_file(c).ok().as_deref() == want)
            });
            let log_ok = log_path.is_some();
            // the label counts only when that log shows the operation and the
            // category (a relabelled row with the original log does not)
            let established = log_path
                .as_ref()
                .map(|lp| std::fs::read_to_string(lp).map_err(|_| "log unreadable").and_then(|t| crate::domain::acquisition::obstruction_established(&op, category, &t)));
            let checked = o["evidence"].is_object() && matches!(established, Some(Ok(())));
            let fresh = o.pointer("/evidence/environment/source_revision").is_some_and(|r| Some(r) == acq_manifest.get("source_revision"));
            let f = AdmissionFacts {
                relationship_state: if log_ok { state::VERIFIED_RELATIONSHIP } else { state::VERIFICATION_PENDING }.into(),
                task_target_checked: checked,
                provenance_complete: log_ok,
                license_allowed: license_ok, axioms_standard: true,
                environment_bound: o.pointer("/evidence/environment/toolchain").is_some_and(Value::is_string),
                split_assigned: true, leakage_free: true, dependencies_available: true, evidence_fresh: fresh,
                revoked: false,
            };
            let (st, failed) = admit(&f);
            tasks.push(json!({
                "task": "H-obstruction-recognition",
                "record_id": crate::domain::accounting::sha256_hex(format!("H\u{0}{line}").as_bytes()),
                "split": split_of(&a.split_seed, &format!("op:{op}")), "group": format!("op:{op}"),
                "admission_state": st, "failed_checks": failed,
                "input": {"operation": op, "evidence": o["evidence"]},
                "target": {"category": o["category"], "detail": o["detail"],
                           "category_established_by_log": match &established {
                               Some(Ok(())) => json!(true),
                               Some(Err(why)) => json!({"established": false, "reason": why}),
                               None => json!({"established": false, "reason": "log missing or digest differs"}),
                           }},
                "evidence": [o.pointer("/evidence/sha256")],
            }));
            h_count += 1;
        }
    }
    // Verification view: every relationship, admitted only when verified.
    let mut verification = Vec::new();
    for r in &rels {
        let (l, rt) = (r["left"]["name"].as_str().unwrap_or(""), r["right"]["name"].as_str().unwrap_or(""));
        let (st, failed, _) = admit_rec(&[r], &[l, rt], r["admission_state"] == json!(state::VERIFIED_RELATIONSHIP));
        verification.push(json!({
            "view": "verification", "record_id": r["relationship_id"], "split": split(l), "group": group.get(l),
            "admission_state": st, "failed_checks": failed,
            "input": {"left": {"name": l, "statement_ref": r["left"]["statement_ref"]},
                      "right": {"name": rt, "statement_ref": r["right"]["statement_ref"]},
                      "proposed": r["relation"], "environment": r.pointer("/verification/environment/binding_manifest_sha256")},
            "target": {"result": r["verification"]["result"], "promoted": r["verification"]["promoted"],
                       "axioms": r["verification"]["axioms"], "independent": r.pointer("/independent_check/row/verdict")},
            "evidence": [r["relationship_id"]],
        }));
    }

    // 3. views, each a projection of the task records
    let sft: Vec<Value> = tasks.iter().map(|t| json!({"view": "sft", "record_id": t["record_id"], "task": t["task"], "split": t["split"],
        "admission_state": t["admission_state"], "failed_checks": t["failed_checks"],
        "prompt": t["input"], "completion": t["target"], "evidence": t["evidence"]})).collect();
    let retrieval: Vec<Value> = tasks.iter().filter(|t| t["task"] == "A-existing-theorem-recognition").map(|t| json!({
        "view": "retrieval", "record_id": t["record_id"], "split": t["split"], "admission_state": t["admission_state"],
        "failed_checks": t["failed_checks"], "query": t["input"]["statement"], "positives": [t["target"]["existing"]],
        "negatives": [], "negatives_reason": "no verified negative: an unverified candidate is not a negative",
        "evidence": t["evidence"]})).collect();
    // Ranking: within one statement-key cluster, a candidate with a verified
    // relationship to the query ranks above one sharing only the key.
    let mut ranking = Vec::new();
    let mut by_rep: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
    for r in &rels {
        by_rep.entry(r.pointer("/discovery/representative").and_then(Value::as_str).unwrap_or("")).or_default().push(r);
    }
    for (rep, rs) in &by_rep {
        let ver: Vec<&&Value> = rs.iter().filter(|r| r["admission_state"] == json!(state::VERIFIED_RELATIONSHIP)).collect();
        let unv: Vec<&&Value> = rs.iter().filter(|r| r["admission_state"] != json!(state::VERIFIED_RELATIONSHIP)).collect();
        if ver.is_empty() || unv.is_empty() {
            continue;
        }
        let ev: Vec<&Value> = ver.iter().chain(unv.iter()).map(|r| &r["relationship_id"]).collect();
        let used: Vec<&Value> = ver.iter().map(|r| **r).collect();
        let (mut st, mut failed, _) = admit_rec(&used, &[rep], true);
        // the row shows both tiers, so a revocation in either tier revokes it
        if unv.iter().any(|r| r["relationship_id"].as_str().is_some_and(|id| revoked.contains(id))) {
            st = state::REVOKED.to_owned();
            failed = vec!["revoked".to_owned()];
        }
        ranking.push(json!({"view": "ranking", "record_id": crate::domain::accounting::sha256_hex(format!("R\u{0}{rep}").as_bytes()),
            "split": split(rep), "admission_state": st, "failed_checks": failed, "query": rep,
            "ranked": ver.iter().map(|r| &r["right"]["name"]).chain(unv.iter().map(|r| &r["right"]["name"])).collect::<Vec<_>>(),
            "tiers": [ver.len(), unv.len()],
            "criterion": "kernel-verified relationship to the query above a shared statement key without verification",
            "evidence": ev}));
    }
    let preference: Vec<Value> = Vec::new();

    // Stage every file in a private sibling directory, then publish it with
    // one rename: a rename onto a non-empty directory fails, so of two runs
    // aimed at one directory exactly one publishes and the files always match
    // their manifest.
    let parent = a.out.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    std::fs::create_dir_all(parent).map_err(|e| io(parent, e))?;
    let leaf = a.out.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "dataset".into());
    let stage = parent.join(format!(".{leaf}.staging.{}.{}", std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos())));
    std::fs::create_dir(&stage).map_err(|e| io(&stage, e))?;
    struct StageGuard(PathBuf);
    impl Drop for StageGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _guard = StageGuard(stage.clone());
    let mut hashes = BTreeMap::new();
    let mut counts = BTreeMap::new();
    for (name, rows) in [("sft", &sft), ("retrieval", &retrieval), ("ranking", &ranking), ("preference", &preference), ("verification", &verification)] {
        let path = stage.join(format!("{name}.jsonl"));
        hashes.insert(name, write_jsonl(&path, rows)?);
        let mut c: BTreeMap<String, usize> = BTreeMap::new();
        for r in rows.iter() {
            *c.entry(format!("{}/{}", r["split"].as_str().unwrap_or("-"), r["admission_state"].as_str().unwrap_or("-"))).or_default() += 1;
        }
        counts.insert(name, json!({"records": rows.len(), "by_split_state": c}));
    }
    let mut exclusions: BTreeMap<String, usize> = BTreeMap::new();
    let mut task_counts: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for v in &verification {
        for f in v["failed_checks"].as_array().into_iter().flatten() {
            *exclusions.entry(format!("verification/{}", f.as_str().unwrap_or(""))).or_default() += 1;
        }
    }
    for t in &tasks {
        *task_counts.entry(t["task"].as_str().unwrap_or("").to_owned()).or_default().entry(t["admission_state"].as_str().unwrap_or("").to_owned()).or_default() += 1;
        for f in t["failed_checks"].as_array().into_iter().flatten() {
            *exclusions.entry(format!("{}/{}", t["task"].as_str().unwrap_or(""), f.as_str().unwrap_or(""))).or_default() += 1;
        }
    }
    // known-leakage audit: no two declarations of one group in two splits;
    // the module-hash split of the phase 11 plan for comparison
    let mut cross_split_pairs = 0usize;
    let mut cross_split_by_module = 0usize;
    for f in &families {
        let ms: Vec<&str> = f["members"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
        for i in 0..ms.len() {
            for j in i + 1..ms.len() {
                if split(ms[i]) != split(ms[j]) {
                    cross_split_pairs += 1;
                }
                let md = |n: &str| facts.get(n).and_then(|f| f["module"].as_str()).unwrap_or("").to_owned();
                if split_of(&a.split_seed, &format!("module:{}", md(ms[i]))) != split_of(&a.split_seed, &format!("module:{}", md(ms[j]))) {
                    cross_split_by_module += 1;
                }
            }
        }
    }
    let groups: BTreeSet<&String> = group.values().collect();
    let manifest = json!({
        "schema": DATASET_MANIFEST_SCHEMA,
        "authority_effect": crate::outcome::AUTHORITY_EFFECT,
        "dataset_version": DATASET_VERSION,
        "source_revision": acq_manifest.get("source_revision"),
        "corpus_generation": generation,
        "extraction": {"acquisition_manifest_sha256": sha_file(&man_path)?, "acquisition_schema": acq_manifest.get("schema"),
                       "relationships_jsonl_sha256": acq_manifest.pointer("/outputs/relationships_jsonl_sha256"),
                       "families_json_sha256": acq_manifest.pointer("/outputs/families_json_sha256")},
        "verification_policy": "kernel-definitional rfl replay in a bound environment (aleph-ir audit --verify-top); standard axioms only",
        "admission_policy": {"name": ADMISSION_POLICY, "checks": ["relationship verified", "task target checked", "provenance complete",
            "license allowed", "axiom policy", "environment bound", "split assigned", "no split leakage", "dependencies available",
            "evidence fresh", "not revoked"], "allowed_licenses": ALLOWED_LICENSES},
        "normalization": {"statement_key": crate::domain::normalize::L2A_VERSION, "content_address": "expr-merkle/v1"},
        "split": {"seed": a.split_seed, "method": "SHA-256(split/v1, seed, leakage group) mod 100: <80 train, <90 validation, else test",
                  "group_keys": ["family", "statement content address", "l2a statement key", "cluster membership"],
                  "groups": groups.len(), "declarations": facts.len(),
                  "family_pairs_across_splits": cross_split_pairs,
                  "family_pairs_across_splits_if_split_by_module": cross_split_by_module,
                  "scope": "separates known families and shared statement keys only; semantic non-leakage is not established (renamed restatements with other normal forms, common proof templates, near-identical schemas and historical versions are not detected)"},
        "family_assignment": {"families": families.len()},
        "task_counts": task_counts,
        "empty_task_families": {
            "B-proof-reuse": "no new Lean proof was generated and kernel-checked in this phase",
            "C-mathematical-translation": "no translation checker; unsupported translations are not generated",
            "D-definition-and-theorem-retrieval": "no relevance judgments; relevance is not correctness",
            "E-schema-application": "no checked schema instantiation; a structural match is not admissibility",
            "F-hard-negative-discrimination": "no REFUTED_RELATIONSHIP in the evidence; a failed tactic or timeout is not inequivalence",
            "H-obstruction-recognition": if h_count == 0 { "no obstruction evidence file given" } else { "" },
        },
        "views": counts,
        "empty_views": {"ranking": if ranking.is_empty() { "no cluster holds both a verified and an unverified candidate, so the criterion orders nothing" } else { "" },
                        "preference": "no justified preference criterion: no pair of verified answers with a checked ordering, and answers are not manufactured by corrupting valid Lean"},
        "content_hashes": hashes,
        "exclusion_reasons": exclusions,
        "license_policy": acq_manifest.get("license"),
        "revocations": revoked.len(),
    });
    let staged_manifest = stage.join("manifest.json");
    std::fs::write(&staged_manifest, serde_json::to_vec_pretty(&manifest).unwrap_or_default()).map_err(|e| io(&staged_manifest, e))?;
    if let Err(e) = std::fs::rename(&stage, &a.out) {
        // an existing non-empty destination (another run published first)
        if a.out.exists() {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "dataset-exists",
                format!("{} was published by another run while this one ran: {e}", a.out.display()),
            )));
        }
        return Err(io(&a.out, e));
    }
    Ok(MathematicalOutcome::Accepted(manifest))
}
