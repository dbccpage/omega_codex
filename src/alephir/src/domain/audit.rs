//! `aleph-ir audit` domain logic (TARGET 008): duplicate clusters, replay
//! candidate selection, replay verdict acceptance, dependency hubs and the
//! IR4-style trim candidates.
//!
//! AuthorityEffect: None. Pure: no file system, process or clock. The
//! application layer reads the corpus, runs Lean and writes the dossier.
//!
//! Trim rule (IR4Closure view, `Aleph/Core/1.2.AlephIR.lean`): keep every
//! declaration some other corpus declaration depends on, every declaration
//! that carries an elaboration attribute, and one representative of each
//! replay-verified duplicate cluster. A declaration is a removal candidate
//! only when all of the following are recorded facts:
//!
//! * the dependency lists of the whole corpus are complete, and it has zero
//!   reverse dependents in the corpus;
//! * its attributes were queried (`attributes.status = queried`) and it has
//!   none of `simp`, `instance`, `coe`, `ext` or a non-default reducibility;
//! * it is not a compiler-generated companion (constructor, recursor,
//!   structure projection or equation lemma of a corpus inductive);
//! * for a redundant duplicate: Lean replayed `@d = @rep` by `rfl` with the
//!   standard axiom policy and the verifier promoted the edge.
//!
//! Because a candidate has no reverse dependent, removing any set of
//! candidates leaves every remaining declaration's dependency list inside the
//! remaining corpus (checked again by [`trim_closure_check`]).
//!
//! These facts give *scoped candidates*, not a certificate (review 1872 F5):
//! an elaborator, a macro or a downstream client can look a name up without
//! a recorded dependency. A removal set is offered only after a clean
//! rebuild of the project with the candidates' source ranges removed
//! succeeded ([`apply_rebuild`]); the status is then
//! `rebuild-verified-scoped`, and the removal is a breaking change to the
//! project's public interface (clients outside the project are not checked).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

pub const AUDIT_SCHEMA: &str = "aleph_ir.audit-dossier/v1";
pub const STANDARD_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
/// Verifier classes that are declaration-wide definitional equality.
pub const PROMOTING_CLASSES: [&str; 2] = ["exact-structural", "kernel-definitional"];
const GENERATED_SUFFIXES: [&str; 12] = [
    "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "inj", "injEq",
    "sizeOf_spec", "below", "brecOn", "mk",
];

/// Attribute facts of one declaration, from export-ir-v2 `attributes`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct AttrFacts {
    /// `queried`, `not-queried`, or `absent` (no `attributes` object).
    pub status: String,
    /// Elaboration attributes present (`simp`, `instance`, `coe`, `ext`,
    /// `reducibility:<value>`).
    pub elaboration: Vec<String>,
    /// What the exporter says it could not query (user attributes, ...).
    pub not_queried: Vec<String>,
}

fn nonempty(v: Option<&Value>) -> bool {
    match v {
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Bool(b)) => *b,
        Some(Value::Null) | None => false,
        Some(_) => true,
    }
}

impl AttrFacts {
    pub fn from_record(record: &Value) -> Self {
        let Some(a) = record.get("attributes").filter(|a| a.is_object()) else {
            return Self { status: "absent".into(), ..Self::default() };
        };
        let status = a.get("status").and_then(Value::as_str).unwrap_or("absent").to_owned();
        let mut elaboration = Vec::new();
        for key in ["simp", "instance", "coe", "ext"] {
            if nonempty(a.get(key)) {
                elaboration.push(key.to_owned());
            }
        }
        if nonempty(a.get("coe_decl")) && !elaboration.iter().any(|e| e == "coe") {
            elaboration.push("coe".to_owned());
        }
        let red = a.get("reducibility").and_then(Value::as_str);
        match red {
            Some("semireducible") | None => {
                if nonempty(a.get("reducible")) || nonempty(a.get("irreducible")) {
                    elaboration.push("reducibility:flag".to_owned());
                }
            }
            Some(other) => elaboration.push(format!("reducibility:{other}")),
        }
        if nonempty(a.get("reducibility_entries"))
            && !elaboration.iter().any(|e| e.starts_with("reducibility:"))
        {
            elaboration.push("reducibility:entries".to_owned());
        }
        let not_queried = a
            .get("not_queried")
            .and_then(Value::as_array)
            .map(|v| v.iter().filter_map(Value::as_str).map(str::to_owned).collect())
            .unwrap_or_default();
        Self { status, elaboration, not_queried }
    }
}

/// What the audit needs from one declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditDecl {
    pub name: String,
    pub module: String,
    pub kind: String,
    pub universe_count: u64,
    pub l2a: Option<String>,
    pub type_key: Option<String>,
    /// Complete direct dependency list, or `None` (incomplete or absent).
    pub deps: Option<Vec<String>>,
    pub attrs: AttrFacts,
    /// Build identity of the record ([`decl_identity`]); `None` when the
    /// record lacks a part it needs.
    pub identity: Option<String>,
    /// The type is a bare universe (`Sort u`, `Type`, `Prop`): a cluster of
    /// such declarations is structurally legitimate but says nothing about
    /// their mathematics (phase 10.1C).
    pub type_is_sort: bool,
}

impl AuditDecl {
    pub fn from_record(
        record: &Value,
        module: &str,
        name: &str,
        kind: &str,
        universe_count: u64,
        l2a: Option<String>,
        type_key: Option<String>,
    ) -> Self {
        let complete = matches!(
            record.get("deps_value_status").and_then(Value::as_str),
            Some("complete" | "not-applicable")
        ) && record.get("schema").and_then(Value::as_str) == Some("export-ir-v2");
        let deps = if complete {
            record.get("deps_direct").and_then(Value::as_array).and_then(|a| {
                a.iter().map(|x| x.as_str().map(str::to_owned)).collect::<Option<Vec<_>>>()
            })
        } else {
            None
        };
        Self {
            name: name.to_owned(),
            module: module.to_owned(),
            kind: kind.to_owned(),
            universe_count,
            l2a,
            type_key,
            deps,
            attrs: AttrFacts::from_record(record),
            identity: decl_identity(record),
            type_is_sort: record
                .get("type_tree")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(Value::as_str)
                == Some("sort"),
        }
    }
}

/// Reverse-dependency index over the corpus.
#[derive(Clone, Debug)]
pub struct RevIndex {
    /// In-corpus reverse dependents per name (self-references excluded).
    pub reverse: BTreeMap<String, BTreeSet<String>>,
    /// Every declaration has a complete dependency list.
    pub complete: bool,
    pub incomplete_names: Vec<String>,
    /// Names held by two or more declarations.
    pub ambiguous: Vec<String>,
}

pub fn rev_index(decls: &[AuditDecl]) -> RevIndex {
    let mut names: BTreeMap<&str, usize> = BTreeMap::new();
    for d in decls {
        *names.entry(d.name.as_str()).or_default() += 1;
    }
    let mut reverse: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut incomplete_names = Vec::new();
    for d in decls {
        match &d.deps {
            None => incomplete_names.push(d.name.clone()),
            Some(deps) => {
                for dep in deps {
                    if dep != &d.name && names.contains_key(dep.as_str()) {
                        reverse.entry(dep.clone()).or_default().insert(d.name.clone());
                    }
                }
            }
        }
    }
    incomplete_names.sort();
    let ambiguous: Vec<String> =
        names.iter().filter(|(_, &c)| c > 1).map(|(n, _)| (*n).to_owned()).collect();
    RevIndex {
        reverse,
        complete: incomplete_names.is_empty() && ambiguous.is_empty(),
        incomplete_names,
        ambiguous,
    }
}

impl RevIndex {
    pub fn count(&self, name: &str) -> usize {
        self.reverse.get(name).map_or(0, BTreeSet::len)
    }
}

/// Compiler-generated companion of a corpus inductive or constructor
/// (`T.rec`, `T.casesOn`, `T.mk.injEq`, `T.field` projections, ...), or a
/// constructor/recursor/inductive itself. Never a removal candidate.
pub fn is_generated(d: &AuditDecl, type_names: &BTreeSet<String>) -> bool {
    if matches!(d.kind.as_str(), "ctor" | "recursor" | "inductive" | "axiom" | "quot" | "opaque") {
        return true;
    }
    let Some((parent, last)) = d.name.rsplit_once('.') else {
        return false;
    };
    // `T.mk.injEq`: the parent `T.mk` is a constructor name.
    if !type_names.contains(parent) {
        return false;
    }
    // A child of a corpus inductive/ctor with a known generated last
    // component or an equation/match/proof auxiliary. Structure projections
    // carry `reducibility:reducible` and are stopped by the attribute gate.
    GENERATED_SUFFIXES.contains(&last)
        || last.starts_with("eq_")
        || last.starts_with("match_")
        || last.starts_with("proof_")
        || last.starts_with('_')
}

/// One statement cluster (equal L2a keys) with every member.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DupCluster {
    pub key: String,
    pub members: Vec<String>,
    pub distinct_type_keys: usize,
    pub distinct_modules: usize,
    /// Kept member: standard-only axioms first, then elaboration
    /// attributes, then most reverse dependents, then name.
    pub representative: String,
    /// What equal statement keys mean for this cluster (phase 10.1C), see
    /// [`ClusterClass`]; clusters are ranked by it before size.
    #[serde(default)]
    pub class: String,
}

/// Cluster classes in ranking order (phase 10.1C). Only theorem clusters say
/// "the same proposition is stated twice"; equal types of definitions do not
/// say the definitions behave alike (their values were not compared).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClusterClass {
    /// Every member a user-named theorem, in two or more modules.
    CrossModuleTheorem,
    /// Every member a user-named theorem, all in one module.
    SameModuleTheorem,
    /// Some member is a definition (or opaque): equal types only.
    DefinitionType,
    /// Some member is an auxiliary or generated name.
    GeneratedAuxiliary,
    /// The common type is a bare universe.
    TrivialType,
}

impl ClusterClass {
    pub fn as_str(self) -> &'static str {
        match self {
            ClusterClass::CrossModuleTheorem => "cross-module-theorem",
            ClusterClass::SameModuleTheorem => "same-module-theorem",
            ClusterClass::DefinitionType => "definition-type-only",
            ClusterClass::GeneratedAuxiliary => "generated-auxiliary",
            ClusterClass::TrivialType => "trivial-type",
        }
    }
    pub fn rank_of(s: &str) -> u8 {
        match s {
            "cross-module-theorem" => 0,
            "same-module-theorem" => 1,
            "definition-type-only" => 2,
            "generated-auxiliary" => 3,
            _ => 4,
        }
    }
}

/// A name component that marks an auxiliary or compiler-made declaration
/// (`_proof_1`, `match_2`, `eq_1`, `proof_3`, `_private`, numeric).
pub fn is_auxiliary_name(name: &str) -> bool {
    name.split('.').any(|c| {
        c.starts_with('_')
            || c.starts_with("match_")
            || c.starts_with("proof_")
            || c.starts_with("eq_")
            || c.parse::<u64>().is_ok()
    })
}

/// Auxiliary name, or a compiler-made companion by its last component
/// (`T.mk.inj`, `T.mk.injEq`, `C.mk.congr_simp`, `T.rec`, ...).
pub fn is_generated_name(name: &str) -> bool {
    let last = name.rsplit('.').next().unwrap_or(name);
    is_auxiliary_name(name) || GENERATED_SUFFIXES.contains(&last) || last == "congr_simp"
}

/// Class of a cluster from its user-named members: generated companions
/// (which may share a user theorem's statement) neither make nor break a
/// theorem class; with fewer than two user-named members it is generated.
pub fn classify_cluster(members: &[&AuditDecl]) -> ClusterClass {
    if members.iter().any(|d| d.type_is_sort) {
        return ClusterClass::TrivialType;
    }
    let user: Vec<&&AuditDecl> = members.iter().filter(|d| !is_generated_name(&d.name)).collect();
    if user.len() < 2 {
        return ClusterClass::GeneratedAuxiliary;
    }
    // Phase 10.1C: the class follows the user-named theorems. A definition
    // sharing their type (an `abbrev` alias of a theorem, say) does not hide a
    // theorem duplicate; it stays a member of the cluster.
    let thms: Vec<&&&AuditDecl> = user.iter().filter(|d| d.kind == "theorem").collect();
    if thms.len() < 2 {
        return ClusterClass::DefinitionType;
    }
    let mods: BTreeSet<&str> = thms.iter().map(|d| d.module.as_str()).collect();
    if mods.len() >= 2 {
        ClusterClass::CrossModuleTheorem
    } else {
        ClusterClass::SameModuleTheorem
    }
}

/// Facts used to choose a representative.
pub struct RepFacts<'a> {
    pub clean: &'a dyn Fn(&str) -> bool,
}

pub fn dup_clusters(decls: &[AuditDecl], rev: &RevIndex, facts: &RepFacts<'_>) -> Vec<DupCluster> {
    let mut by: BTreeMap<&str, Vec<&AuditDecl>> = BTreeMap::new();
    for d in decls {
        if let Some(k) = &d.l2a {
            by.entry(k.as_str()).or_default().push(d);
        }
    }
    let mut out: Vec<DupCluster> = by
        .into_iter()
        .filter(|(_, m)| m.len() >= 2)
        .map(|(k, mut m)| {
            let class = classify_cluster(&m);
            // Review of #1901: a theorem cluster is represented by a theorem,
            // never by a definition that shares its type.
            let theorem_class = matches!(class, ClusterClass::CrossModuleTheorem | ClusterClass::SameModuleTheorem);
            m.sort_by(|a, b| {
                // Phase 10.1C: a user-named member represents before a generated one.
                let ka = (theorem_class && a.kind != "theorem", is_generated_name(&a.name), !(facts.clean)(&a.name), a.attrs.elaboration.is_empty(), usize::MAX - rev.count(&a.name));
                let kb = (theorem_class && b.kind != "theorem", is_generated_name(&b.name), !(facts.clean)(&b.name), b.attrs.elaboration.is_empty(), usize::MAX - rev.count(&b.name));
                ka.cmp(&kb).then_with(|| a.name.cmp(&b.name))
            });
            let tkeys: BTreeSet<&str> = m.iter().filter_map(|d| d.type_key.as_deref()).collect();
            let mods: BTreeSet<&str> = m.iter().map(|d| d.module.as_str()).collect();
            DupCluster {
                class: class.as_str().to_owned(),
                key: k.to_owned(),
                representative: m[0].name.clone(),
                distinct_type_keys: tkeys.len(),
                distinct_modules: mods.len(),
                members: m.iter().map(|d| d.name.clone()).collect(),
            }
        })
        .collect();
    // Phase 10.1C: rank by class first (cross-module theorems lead), then
    // size, then key. Lower classes stay in the list for other analyses.
    out.sort_by(|a, b| {
        ClusterClass::rank_of(&a.class)
            .cmp(&ClusterClass::rank_of(&b.class))
            .then_with(|| b.members.len().cmp(&a.members.len()))
            .then_with(|| a.key.cmp(&b.key))
    });
    out
}

/// One replay candidate pair `(representative, member)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayCandidate {
    pub cluster_key: String,
    pub left: String,
    pub right: String,
    pub left_universe_count: u64,
    pub right_universe_count: u64,
    /// Digest of the request this pair is sent under ([`request_id`]); empty
    /// until the pair is sent. A row is judged only against its own request.
    #[serde(default)]
    pub request_id: String,
}

/// What one audit run asks the verifier, apart from the pair itself.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequestContext {
    /// 128 random bits, hex: a row of an earlier run never fits this one.
    pub nonce: String,
    pub binding_manifest_sha256: String,
    pub input_sha256: Vec<String>,
    pub imports: Vec<String>,
    pub axiom_policy: Vec<String>,
    /// SHA-256 of `verify_replay.py`, or `absent`.
    pub verifier_sha256: String,
}

/// SHA-256 over the context and the pair (review 1872 F10). The verifier
/// copies it into the row; [`judge_rows`] refuses a row that carries another
/// one. It binds a row to its request; it does not authenticate the verifier.
pub fn request_id(ctx: &RequestContext, c: &ReplayCandidate) -> String {
    let v = serde_json::json!([
        "replay-request/v1", ctx.nonce, ctx.binding_manifest_sha256, ctx.input_sha256, ctx.imports,
        ctx.axiom_policy, ctx.verifier_sha256, c.left, c.right, c.left_universe_count, c.right_universe_count
    ]);
    crate::domain::accounting::sha256_hex(v.to_string().as_bytes())
}

/// Pairs for the top `top` clusters, at most `max_members` members each
/// (beyond the representative). Names with more than 8 universe parameters
/// are skipped (the verifier's range).
pub fn replay_candidates(
    clusters: &[DupCluster],
    decls: &BTreeMap<&str, &AuditDecl>,
    top: usize,
    max_members: usize,
) -> Vec<ReplayCandidate> {
    let mut out = Vec::new();
    for c in clusters.iter().take(top) {
        let Some(rep) = decls.get(c.representative.as_str()) else { continue };
        for m in c.members.iter().filter(|m| **m != c.representative).take(max_members) {
            let Some(d) = decls.get(m.as_str()) else { continue };
            if rep.universe_count > 8 || d.universe_count > 8 {
                continue;
            }
            out.push(ReplayCandidate {
                cluster_key: c.key.clone(),
                left: rep.name.clone(),
                right: d.name.clone(),
                left_universe_count: rep.universe_count,
                right_universe_count: d.universe_count,
                request_id: String::new(),
            });
        }
    }
    out
}

/// Verdict for one candidate after replay.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayVerdict {
    pub left: String,
    pub right: String,
    pub promoted: bool,
    pub class: String,
    pub axioms: Vec<String>,
    pub reason: String,
    /// Index of the verifier row in `replay/rows.json`, when present.
    pub row_index: Option<usize>,
}

/// Accept a verifier row only if it carries this candidate's request id and
/// names, the
/// verifier promoted it, the class is declaration-wide definitional, the
/// universe counts are the requested ones and every axiom is standard.
pub fn judge_rows(cands: &[ReplayCandidate], rows: Option<&[Value]>) -> Vec<ReplayVerdict> {
    let mut by_pair: BTreeMap<(&str, &str), Vec<usize>> = BTreeMap::new();
    if let Some(rows) = rows {
        for (i, r) in rows.iter().enumerate() {
            if let (Some(l), Some(rt)) = (r.get("left").and_then(Value::as_str), r.get("right").and_then(Value::as_str)) {
                by_pair.entry((l, rt)).or_default().push(i);
            }
        }
    }
    cands
        .iter()
        .map(|c| {
            let mut v = ReplayVerdict {
                left: c.left.clone(),
                right: c.right.clone(),
                promoted: false,
                class: "not-replayed".into(),
                axioms: Vec::new(),
                reason: String::new(),
                row_index: None,
            };
            let Some(rows) = rows else {
                v.reason = "replay not run".into();
                return v;
            };
            let ix = by_pair.get(&(c.left.as_str(), c.right.as_str()));
            let Some(ix) = ix else {
                v.reason = "verifier returned no row for this pair".into();
                return v;
            };
            if ix.len() != 1 {
                v.reason = format!("verifier returned {} rows for this pair", ix.len());
                return v;
            }
            let r = &rows[ix[0]];
            v.row_index = Some(ix[0]);
            if c.request_id.is_empty() || r.get("request_id").and_then(Value::as_str) != Some(c.request_id.as_str()) {
                v.reason = "row not bound to this request".into();
                return v;
            }
            v.class = r.get("class").and_then(Value::as_str).unwrap_or("absent").to_owned();
            let axioms: Option<Vec<String>> = r.get("axioms").and_then(Value::as_array).and_then(|a| {
                a.iter().map(|x| x.as_str().map(str::to_owned)).collect()
            });
            v.axioms = axioms.clone().unwrap_or_default();
            let lu = r.get("left_universes").and_then(Value::as_array).map(Vec::len);
            let ru = r.get("right_universes").and_then(Value::as_array).map(Vec::len);
            let promoted = r.get("edge_promoted").and_then(Value::as_bool) == Some(true);
            v.reason = if !promoted {
                "verifier did not promote the edge".into()
            } else if !PROMOTING_CLASSES.contains(&v.class.as_str()) {
                format!("class {} is not declaration-wide definitional equality", v.class)
            } else if axioms.is_none() {
                "row has no axiom list".into()
            } else if let Some(bad) = v.axioms.iter().find(|a| !STANDARD_AXIOMS.contains(&a.as_str())) {
                format!("non-standard axiom {bad}")
            } else if lu.is_some_and(|n| n as u64 != c.left_universe_count)
                || ru.is_some_and(|n| n as u64 != c.right_universe_count)
            {
                "universe counts in the row differ from the candidate".into()
            } else {
                v.promoted = true;
                "rfl replayed under the standard axiom policy; edge promoted".into()
            };
            v
        })
        .collect()
}

/// Removal certificate for one declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrimCertificate {
    pub name: String,
    pub module: String,
    pub kind: String,
    pub reverse_dependents_in_corpus: usize,
    pub attribute_status: String,
    pub elaboration_attributes: Vec<String>,
    /// Attribute kinds the exporter could not query: not covered by this
    /// certificate.
    pub attribute_scope_not_covered: Vec<String>,
    /// For a redundant duplicate: the kept declaration and its replay row.
    pub kept_duplicate: Option<String>,
    pub replay_row_index: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrimRefusal {
    pub name: String,
    pub reasons: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrimReport {
    /// `scoped-candidates` (dependency facts only, no rebuild yet),
    /// `rebuild-verified-scoped` (a clean rebuild without the removals
    /// succeeded), or `refused:<code>` for the whole corpus.
    pub status: String,
    pub status_detail: String,
    pub removable_duplicates: Vec<TrimCertificate>,
    pub refused_duplicates: Vec<TrimRefusal>,
    /// Unreferenced, attribute-free theorems that are not duplicates: dead
    /// lemma candidates, or the project's final results.
    pub unreferenced_theorems: Vec<TrimCertificate>,
    pub unreferenced_theorems_total: usize,
    /// After removing every candidate, remaining declarations that depend
    /// on a removed one (must be empty).
    pub closure_violations: Vec<String>,
    /// The clean rebuild without the removals (`null` until checked).
    #[serde(default)]
    pub rebuild: Value,
    /// What the removal does to the project's public interface.
    #[serde(default)]
    pub public_interface: Value,
}

/// Status before any rebuild: the dependency facts alone.
pub const TRIM_SCOPED: &str = "scoped-candidates";
pub const TRIM_REBUILT: &str = "rebuild-verified-scoped";

/// Outcome of a clean rebuild of the project with the candidates removed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RebuildOutcome {
    /// `ran`, or why it could not run (`unavailable:<detail>`).
    pub status: String,
    pub exit: Option<i32>,
    pub detail: String,
    pub record: Value,
}

/// Fold a rebuild outcome into a scoped trim report: only a successful clean
/// rebuild keeps the removals; anything else moves them to the refusals.
pub fn apply_rebuild(report: &mut TrimReport, outcome: &RebuildOutcome) {
    report.rebuild = outcome.record.clone();
    if report.status != TRIM_SCOPED {
        return;
    }
    let ok = outcome.status == "ran" && outcome.exit == Some(0);
    let removed: Vec<String> = report.removable_duplicates.iter().map(|c| c.name.clone()).collect();
    if ok {
        report.status = TRIM_REBUILT.into();
        report.status_detail = format!(
            "a clean rebuild of the project without these {} declarations succeeded; clients outside the project were not checked",
            removed.len()
        );
        report.public_interface = serde_json::json!({
            "status": "breaking",
            "removed_names": removed,
            "detail": "every removed name leaves the project's public interface; downstream clients may break",
        });
        return;
    }
    let code = if outcome.status == "ran" { "rebuild-failed" } else { "rebuild-unavailable" };
    report.status = format!("refused:{code}");
    report.status_detail = outcome.detail.clone();
    let why = format!("clean rebuild without the removals: {code}");
    report.refused_duplicates.extend(
        report.removable_duplicates.drain(..).map(|c| TrimRefusal { name: c.name, reasons: vec![why.clone()] }),
    );
    report.public_interface = serde_json::json!({"status": "unchanged", "removed_names": []});
}

/// A declaration's source range: lines 1-based, columns in codepoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceRange {
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
}

impl SourceRange {
    pub fn from_json(v: &Value) -> Option<Self> {
        let g = |k: &str| v.get(k).and_then(Value::as_u64).map(|x| x as usize);
        let r = Self { start_line: g("start_line")?, start_col: g("start_col")?, end_line: g("end_line")?, end_col: g("end_col")? };
        (r.start_line >= 1 && (r.start_line, r.start_col) < (r.end_line, r.end_col)).then_some(r)
    }
}

fn char_offset(text: &str, line: usize, col: usize) -> Option<usize> {
    let mut l = 1usize;
    let mut c = 0usize;
    for (i, ch) in text.char_indices() {
        if l == line && c == col {
            return Some(i);
        }
        if ch == '\n' {
            if l == line {
                return None;
            }
            l += 1;
            c = 0;
        } else {
            c += 1;
        }
    }
    (l == line && c == col).then_some(text.len())
}

/// Remove the given ranges from a source text. Overlapping or out-of-text
/// ranges are an error (nothing is removed silently in part).
pub fn strip_ranges(text: &str, ranges: &[SourceRange]) -> Result<String, String> {
    let mut spans: Vec<(usize, usize)> = Vec::new();
    for r in ranges {
        let a = char_offset(text, r.start_line, r.start_col).ok_or_else(|| format!("range start {r:?} outside the text"))?;
        let b = char_offset(text, r.end_line, r.end_col).ok_or_else(|| format!("range end {r:?} outside the text"))?;
        spans.push((a, b));
    }
    spans.sort();
    if spans.windows(2).any(|w| w[0].1 > w[1].0) {
        return Err("overlapping ranges".into());
    }
    let mut out = String::with_capacity(text.len());
    let mut at = 0;
    for (a, b) in spans {
        out.push_str(&text[at..a]);
        at = b;
    }
    out.push_str(&text[at..]);
    Ok(out)
}

pub struct TrimInputs<'a> {
    pub decls: &'a [AuditDecl],
    pub rev: &'a RevIndex,
    pub clusters: &'a [DupCluster],
    pub verdicts: &'a [ReplayVerdict],
    /// The audited corpus is the whole project (else refused).
    pub corpus_whole: bool,
    pub corpus_whole_detail: String,
    /// Attributes come from one environment that loads every corpus module
    /// (else an attribute added in a later module could be missed).
    pub attributes_final: bool,
    pub attributes_detail: String,
    pub unreferenced_limit: usize,
}

fn gate(d: &AuditDecl, rev: &RevIndex, type_names: &BTreeSet<String>) -> Vec<String> {
    let mut reasons = Vec::new();
    let n = rev.count(&d.name);
    if n > 0 {
        reasons.push(format!("{n} reverse dependents in corpus"));
    }
    if d.attrs.status != "queried" {
        reasons.push(format!("attributes {}", d.attrs.status));
    }
    if !d.attrs.elaboration.is_empty() {
        reasons.push(format!("elaboration attributes {}", d.attrs.elaboration.join(",")));
    }
    if is_generated(d, type_names) {
        reasons.push(format!("generated or kernel kind ({})", d.kind));
    }
    if d.deps.is_none() {
        reasons.push("own dependency list incomplete".into());
    }
    reasons
}

fn cert(d: &AuditDecl, rev: &RevIndex, kept: Option<(&str, Option<usize>)>) -> TrimCertificate {
    TrimCertificate {
        name: d.name.clone(),
        module: d.module.clone(),
        kind: d.kind.clone(),
        reverse_dependents_in_corpus: rev.count(&d.name),
        attribute_status: d.attrs.status.clone(),
        elaboration_attributes: d.attrs.elaboration.clone(),
        attribute_scope_not_covered: d.attrs.not_queried.clone(),
        kept_duplicate: kept.map(|k| k.0.to_owned()),
        replay_row_index: kept.and_then(|k| k.1),
    }
}

pub fn trim_report(inp: &TrimInputs<'_>) -> TrimReport {
    let type_names: BTreeSet<String> = inp
        .decls
        .iter()
        .filter(|d| matches!(d.kind.as_str(), "inductive" | "ctor"))
        .map(|d| d.name.clone())
        .collect();
    let by_name: BTreeMap<&str, &AuditDecl> =
        inp.decls.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut report = TrimReport {
        status: TRIM_SCOPED.into(),
        status_detail: "dependency facts only; no rebuild checked yet".into(),
        removable_duplicates: Vec::new(),
        refused_duplicates: Vec::new(),
        unreferenced_theorems: Vec::new(),
        unreferenced_theorems_total: 0,
        closure_violations: Vec::new(),
        rebuild: Value::Null,
        public_interface: Value::Null,
    };
    if !inp.corpus_whole {
        report.status = "refused:corpus-coverage".into();
        report.status_detail = inp.corpus_whole_detail.clone();
    } else if !inp.rev.ambiguous.is_empty() {
        report.status = "refused:ambiguous-names".into();
        report.status_detail = format!("{} names held by more than one declaration", inp.rev.ambiguous.len());
    } else if !inp.attributes_final {
        report.status = "refused:attribute-environment".into();
        report.status_detail = inp.attributes_detail.clone();
    } else if !inp.rev.complete {
        report.status = "refused:dependency-lists-incomplete".into();
        report.status_detail = format!(
            "{} declarations without a complete dependency list (export with --include-proofs in environment mode)",
            inp.rev.incomplete_names.len()
        );
    }
    let certified = report.status == TRIM_SCOPED;
    let mut in_dup: BTreeSet<&str> = BTreeSet::new();
    for c in inp.clusters {
        in_dup.extend(c.members.iter().map(String::as_str));
    }
    for v in inp.verdicts.iter().filter(|v| v.promoted) {
        let Some(d) = by_name.get(v.right.as_str()) else { continue };
        let mut reasons = gate(d, inp.rev, &type_names);
        if !certified {
            reasons.insert(0, report.status.clone());
        }
        if reasons.is_empty() {
            report.removable_duplicates.push(cert(d, inp.rev, Some((&v.left, v.row_index))));
        } else {
            report.refused_duplicates.push(TrimRefusal { name: d.name.clone(), reasons });
        }
    }
    if certified {
        let mut unref: Vec<&AuditDecl> = inp
            .decls
            .iter()
            .filter(|d| d.kind == "theorem" && !in_dup.contains(d.name.as_str()))
            .filter(|d| gate(d, inp.rev, &type_names).is_empty())
            .collect();
        unref.sort_by(|a, b| a.name.cmp(&b.name));
        report.unreferenced_theorems_total = unref.len();
        report.unreferenced_theorems =
            unref.into_iter().take(inp.unreferenced_limit).map(|d| cert(d, inp.rev, None)).collect();
    }
    let removed: BTreeSet<&str> =
        report.removable_duplicates.iter().map(|c| c.name.as_str()).collect();
    report.closure_violations = trim_closure_check(inp.decls, &removed);
    if !report.closure_violations.is_empty() {
        report.status = "refused:closure-violation".into();
        report.status_detail = "a remaining declaration depends on a removal candidate".into();
        report.refused_duplicates.extend(report.removable_duplicates.drain(..).map(|c| TrimRefusal {
            name: c.name,
            reasons: vec!["closure-violation".into()],
        }));
    }
    report
}

/// Remaining declarations whose dependency list names a removed one, or
/// whose dependency list is unknown while something is removed.
pub fn trim_closure_check(decls: &[AuditDecl], removed: &BTreeSet<&str>) -> Vec<String> {
    if removed.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for d in decls.iter().filter(|d| !removed.contains(d.name.as_str())) {
        match &d.deps {
            None => out.push(format!("{}: dependency list unknown", d.name)),
            Some(deps) => {
                if let Some(x) = deps.iter().find(|x| removed.contains(x.as_str())) {
                    out.push(format!("{} -> {x}", d.name));
                }
            }
        }
    }
    out
}

/// Dependency hubs: declarations with the most in-corpus reverse dependents.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Hub {
    pub name: String,
    pub module: String,
    pub reverse_dependents: usize,
}

pub fn hubs(decls: &[AuditDecl], rev: &RevIndex, limit: usize) -> Vec<Hub> {
    let mut v: Vec<Hub> = decls
        .iter()
        .map(|d| Hub { name: d.name.clone(), module: d.module.clone(), reverse_dependents: rev.count(&d.name) })
        .filter(|h| h.reverse_dependents > 0)
        .collect();
    v.sort_by(|a, b| b.reverse_dependents.cmp(&a.reverse_dependents).then_with(|| a.name.cmp(&b.name)));
    v.truncate(limit);
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn decl(name: &str, kind: &str, l2a: Option<&str>, deps: &[&str], attrs: &[&str]) -> AuditDecl {
        AuditDecl {
            name: name.into(),
            module: "M".into(),
            kind: kind.into(),
            universe_count: 0,
            l2a: l2a.map(str::to_owned),
            type_key: l2a.map(str::to_owned),
            deps: Some(deps.iter().map(|s| (*s).to_owned()).collect()),
            attrs: AttrFacts {
                status: "queried".into(),
                elaboration: attrs.iter().map(|s| (*s).to_owned()).collect(),
                not_queried: vec!["user attributes".into()],
            },
            identity: Some(format!("id-{name}")),
            type_is_sort: false,
        }
    }

    fn in_mod(name: &str, module: &str, kind: &str, key: &str) -> AuditDecl {
        AuditDecl { module: module.into(), ..decl(name, kind, Some(key), &[], &[]) }
    }

    #[test]
    fn phase_10_1c_cluster_classes_rank_theorems_first() {
        let mut ty = in_mod("A.T", "M1", "def", "kT", );
        ty.type_is_sort = true;
        let mut ty2 = in_mod("B.T", "M2", "def", "kT");
        ty2.type_is_sort = true;
        let decls = vec![
            ty, ty2,                                                     // 2 members, trivial type
            in_mod("A.d", "M1", "def", "kD"), in_mod("B.d", "M2", "def", "kD"),  // definitions
            in_mod("A.t", "M1", "theorem", "kX"), in_mod("B.t", "M2", "theorem", "kX"),
            in_mod("A.mk.congr_simp", "M1", "theorem", "kG"), in_mod("A.mk.congr_simp", "M2", "theorem", "kG"),
            in_mod("A.s", "M1", "theorem", "kS"), in_mod("A.s2", "M1", "theorem", "kS"),
            // a user pair plus a generated companion stays a theorem cluster,
            // and the representative is user-named
            in_mod("C.mk.inj", "M3", "theorem", "kU"), in_mod("C.u", "M1", "theorem", "kU"), in_mod("D.u", "M2", "theorem", "kU"),
            // an `abbrev` alias of a theorem does not hide the theorem pair
            in_mod("E.alias", "M1", "def", "kA"), in_mod("E.a", "M1", "theorem", "kA"), in_mod("F.a", "M2", "theorem", "kA"),
        ];
        let rev = rev_index(&decls);
        let clean = |_: &str| true;
        let cl = dup_clusters(&decls, &rev, &RepFacts { clean: &clean });
        let classes: Vec<&str> = cl.iter().map(|c| c.class.as_str()).collect();
        assert_eq!(
            classes,
            vec!["cross-module-theorem", "cross-module-theorem", "cross-module-theorem", "same-module-theorem", "definition-type-only",
                 "generated-auxiliary", "trivial-type"]
        );
        assert_eq!(cl[0].members.len(), 3, "the 3-member theorem cluster leads on size");
        assert!(cl.iter().any(|c| c.representative == "C.u"));
        assert!(is_generated_name("X.mk.congr_simp") && is_generated_name("X._proof_1") && !is_generated_name("X.tally_inj"));
    }

    /// Review of #1901 (P2): a theorem cluster is represented by a theorem
    /// even when a definition sharing the type sorts first by every other key.
    #[test]
    fn theorem_clusters_are_represented_by_a_theorem() {
        let decls = vec![
            in_mod("A.alias", "M1", "def", "k"), in_mod("B.t", "M1", "theorem", "k"), in_mod("C.t", "M2", "theorem", "k"),
        ];
        let rev = rev_index(&decls);
        let clean = |_: &str| true;
        let cl = dup_clusters(&decls, &rev, &RepFacts { clean: &clean });
        assert_eq!(cl[0].class, "cross-module-theorem");
        assert_eq!(cl[0].representative, "B.t");
        assert_eq!(cl[0].members, vec!["B.t", "C.t", "A.alias"]);
    }

    fn row(l: &str, r: &str, promoted: bool, class: &str, axioms: &[&str]) -> Value {
        json!({"request_id": "rq", "left": l, "right": r, "edge_promoted": promoted, "class": class, "axioms": axioms,
               "left_universes": [], "right_universes": []})
    }

    #[test]
    fn attributes_are_read_from_export_records() {
        let r = json!({"attributes": {"status": "queried", "simp": [{"x": 1}], "instance": [],
            "coe": [], "coe_decl": false, "ext": [], "reducibility": "semireducible",
            "reducibility_entries": [], "not_queried": ["user"]}});
        let a = AttrFacts::from_record(&r);
        assert_eq!(a.elaboration, vec!["simp"]);
        let r = json!({"attributes": {"status": "queried", "instance": [{}], "reducibility": "instance_reducible",
            "reducibility_entries": [{}]}});
        assert_eq!(AttrFacts::from_record(&r).elaboration, vec!["instance", "reducibility:instance_reducible"]);
        let r = json!({"attributes": {"status": "queried", "coe_decl": true}});
        assert_eq!(AttrFacts::from_record(&r).elaboration, vec!["coe"]);
        assert_eq!(AttrFacts::from_record(&json!({})).status, "absent");
    }

    #[test]
    fn simp_duplicate_is_kept_and_plain_duplicate_is_removable() {
        let decls = vec![
            decl("t", "theorem", Some("K"), &[], &["simp"]),
            decl("t'", "theorem", Some("K"), &[], &[]),
            decl("user", "theorem", None, &["t"], &[]),
        ];
        let rev = rev_index(&decls);
        let clean = |_: &str| true;
        let clusters = dup_clusters(&decls, &rev, &RepFacts { clean: &clean });
        assert_eq!(clusters[0].representative, "t");
        let by: BTreeMap<&str, &AuditDecl> = decls.iter().map(|d| (d.name.as_str(), d)).collect();
        let mut cands = replay_candidates(&clusters, &by, 10, 10);
        cands.iter_mut().for_each(|c| c.request_id = "rq".into());
        assert_eq!(cands.len(), 1);
        let rows = vec![row("t", "t'", true, "kernel-definitional", &["propext"])];
        let verdicts = judge_rows(&cands, Some(&rows));
        assert!(verdicts[0].promoted);
        let rep = trim_report(&TrimInputs {
            decls: &decls,
            rev: &rev,
            clusters: &clusters,
            verdicts: &verdicts,
            corpus_whole: true,
            corpus_whole_detail: String::new(),
            attributes_final: true,
            attributes_detail: String::new(),
            unreferenced_limit: 10,
        });
        assert_eq!(rep.status, TRIM_SCOPED);
        let mut ok = rep.clone();
        let n = ok.removable_duplicates.len();
        apply_rebuild(&mut ok, &RebuildOutcome { status: "ran".into(), exit: Some(0), detail: String::new(), record: json!({"exit": 0}) });
        assert_eq!(ok.status, TRIM_REBUILT);
        assert_eq!(ok.public_interface["removed_names"].as_array().map(Vec::len), Some(n));
        let mut bad = rep.clone();
        apply_rebuild(&mut bad, &RebuildOutcome { status: "ran".into(), exit: Some(1), detail: "x".into(), record: json!({"exit": 1}) });
        assert_eq!(bad.status, "refused:rebuild-failed");
        assert!(bad.removable_duplicates.is_empty());
        assert_eq!(rep.removable_duplicates.len(), 1);
        assert_eq!(rep.removable_duplicates[0].name, "t'");
        assert_eq!(rep.removable_duplicates[0].kept_duplicate.as_deref(), Some("t"));
        assert!(rep.closure_violations.is_empty());
        // `user` is unreferenced and attribute-free: listed, not removable.
        assert_eq!(rep.unreferenced_theorems_total, 1);
    }

    #[test]
    fn simp_member_is_refused_when_it_is_the_replayed_side() {
        let decls = vec![
            decl("a", "theorem", Some("K"), &[], &[]),
            decl("b", "theorem", Some("K"), &[], &["simp"]),
        ];
        let rev = rev_index(&decls);
        // force `a` as representative by making `b` unclean
        let clean = |n: &str| n == "a";
        let clusters = dup_clusters(&decls, &rev, &RepFacts { clean: &clean });
        assert_eq!(clusters[0].representative, "a");
        let by: BTreeMap<&str, &AuditDecl> = decls.iter().map(|d| (d.name.as_str(), d)).collect();
        let mut cands = replay_candidates(&clusters, &by, 10, 10);
        cands.iter_mut().for_each(|c| c.request_id = "rq".into());
        let rows = vec![row("a", "b", true, "kernel-definitional", &[])];
        let verdicts = judge_rows(&cands, Some(&rows));
        let rep = trim_report(&TrimInputs {
            decls: &decls, rev: &rev, clusters: &clusters, verdicts: &verdicts,
            corpus_whole: true, corpus_whole_detail: String::new(), attributes_final: true,
            attributes_detail: String::new(), unreferenced_limit: 10,
        });
        assert!(rep.removable_duplicates.is_empty());
        assert!(rep.refused_duplicates[0].reasons.iter().any(|r| r.contains("simp")));
    }

    #[test]
    fn rows_are_judged_fail_closed() {
        let c = vec![ReplayCandidate { cluster_key: "K".into(), left: "a".into(), right: "b".into(),
            left_universe_count: 0, right_universe_count: 0, request_id: "rq".into() }];
        assert!(!judge_rows(&c, None)[0].promoted);
        assert!(!judge_rows(&c, Some(&[]))[0].promoted);
        let bad_ax = [row("a", "b", true, "kernel-definitional", &["sorryAx"])];
        assert!(judge_rows(&c, Some(&bad_ax))[0].reason.contains("sorryAx"));
        let not_prom = [row("a", "b", false, "kernel-definitional", &[])];
        assert!(!judge_rows(&c, Some(&not_prom))[0].promoted);
        let wrong_class = [row("a", "b", true, "proved-logical-iff", &[])];
        assert!(!judge_rows(&c, Some(&wrong_class))[0].promoted);
        let swapped = [row("b", "a", true, "kernel-definitional", &[])];
        assert!(!judge_rows(&c, Some(&swapped))[0].promoted);
        let twice = [row("a", "b", true, "kernel-definitional", &[]), row("a", "b", true, "kernel-definitional", &[])];
        assert!(!judge_rows(&c, Some(&twice))[0].promoted);
        let mut no_ax = row("a", "b", true, "kernel-definitional", &[]);
        no_ax.as_object_mut().unwrap().remove("axioms");
        assert!(!judge_rows(&c, Some(&[no_ax]))[0].promoted);
        let mut univ = row("a", "b", true, "kernel-definitional", &[]);
        univ["left_universes"] = json!(["u"]);
        assert!(!judge_rows(&c, Some(&[univ]))[0].promoted);
        let ok = [row("a", "b", true, "exact-structural", &["Classical.choice", "Quot.sound", "propext"])];
        assert!(judge_rows(&c, Some(&ok))[0].promoted);
        // Review 1872 F10: the same row under another request, or none.
        for id in [json!("other"), json!(""), json!(7), Value::Null] {
            let mut foreign = ok.clone();
            foreign[0]["request_id"] = id;
            let v = judge_rows(&c, Some(&foreign));
            assert!(!v[0].promoted);
            assert_eq!(v[0].reason, "row not bound to this request");
        }
        let mut unsent = c.clone();
        unsent[0].request_id.clear();
        let mut blank = ok.clone();
        blank[0]["request_id"] = json!("");
        assert!(!judge_rows(&unsent, Some(&blank))[0].promoted);
    }

    #[test]
    fn request_id_changes_with_every_part() {
        let c = ReplayCandidate { cluster_key: "K".into(), left: "a".into(), right: "b".into(),
            left_universe_count: 0, right_universe_count: 0, request_id: String::new() };
        let ctx = RequestContext { nonce: "n".into(), binding_manifest_sha256: "m".into(), input_sha256: vec!["i".into()],
            imports: vec!["M".into()], axiom_policy: vec!["propext".into()], verifier_sha256: "v".into() };
        let base = request_id(&ctx, &c);
        assert_eq!(base, request_id(&ctx.clone(), &c.clone()));
        let mut ids = BTreeSet::from([base]);
        let edits: [fn(&mut RequestContext); 6] = [
            |x| x.nonce.push('x'), |x| x.binding_manifest_sha256.push('x'), |x| x.input_sha256.push("x".into()),
            |x| x.imports.push("x".into()), |x| x.axiom_policy.push("x".into()), |x| x.verifier_sha256.push('x'),
        ];
        for e in edits {
            let mut x = ctx.clone();
            e(&mut x);
            assert!(ids.insert(request_id(&x, &c)));
        }
        let edits: [fn(&mut ReplayCandidate); 4] = [
            |x| x.left.push('x'), |x| x.right.push('x'), |x| x.left_universe_count += 1, |x| x.right_universe_count += 1,
        ];
        for e in edits {
            let mut x = c.clone();
            e(&mut x);
            assert!(ids.insert(request_id(&ctx, &x)));
        }
    }

    #[test]
    fn trim_refused_without_whole_corpus_or_complete_deps() {
        let mut decls = vec![decl("a", "theorem", Some("K"), &[], &[]), decl("b", "theorem", Some("K"), &[], &[])];
        let verdicts = vec![ReplayVerdict { left: "a".into(), right: "b".into(), promoted: true,
            class: "kernel-definitional".into(), axioms: vec![], reason: String::new(), row_index: Some(0) }];
        let rev = rev_index(&decls);
        let clean = |_: &str| true;
        let clusters = dup_clusters(&decls, &rev, &RepFacts { clean: &clean });
        let mk = |decls: &[AuditDecl], rev: &RevIndex, whole: bool| trim_report(&TrimInputs {
            decls, rev, clusters: &clusters, verdicts: &verdicts,
            corpus_whole: whole, corpus_whole_detail: "caller export".into(), attributes_final: true,
            attributes_detail: String::new(), unreferenced_limit: 10,
        });
        let r = mk(&decls, &rev, false);
        assert_eq!(r.status, "refused:corpus-coverage");
        assert!(r.removable_duplicates.is_empty());
        decls.push(AuditDecl { deps: None, ..decl("c", "theorem", None, &[], &[]) });
        let rev2 = rev_index(&decls);
        let r = mk(&decls, &rev2, true);
        assert_eq!(r.status, "refused:dependency-lists-incomplete");
        assert!(r.removable_duplicates.is_empty());
        assert!(r.unreferenced_theorems.is_empty());
    }

    #[test]
    fn generated_companions_are_never_candidates() {
        let mut ind = decl("W", "inductive", None, &[], &[]);
        ind.deps = Some(vec![]);
        let inj = decl("W.mk.injEq", "theorem", None, &[], &[]);
        let ctor = decl("W.mk", "ctor", None, &[], &[]);
        let user = decl("W.lemma", "theorem", None, &[], &[]);
        let names: BTreeSet<String> = ["W".to_owned(), "W.mk".to_owned()].into();
        assert!(is_generated(&ind, &names));
        assert!(is_generated(&ctor, &names));
        assert!(is_generated(&inj, &names));
        assert!(!is_generated(&user, &names));
    }

    #[test]
    fn closure_check_finds_dependents_of_removed() {
        let decls = vec![decl("a", "theorem", None, &[], &[]), decl("b", "theorem", None, &["a"], &[])];
        let removed: BTreeSet<&str> = ["a"].into();
        assert_eq!(trim_closure_check(&decls, &removed), vec!["b -> a"]);
        let removed: BTreeSet<&str> = ["b"].into();
        assert!(trim_closure_check(&decls, &removed).is_empty());
    }
}

// ------------------------------------------------------------ replay binding

/// Build identity of one exported declaration (review 1872 F1): what the
/// replay `@a = @b := rfl` depends on. Kind, universe count, safety, type
/// tree, and for every kind but `theorem` the value tree and the `extra`
/// block (constructors, recursor rules). A theorem's proof is irrelevant to
/// definitional equality and is left out. `None` when the record lacks a
/// part the identity needs (a definition without an extracted value).
pub fn decl_identity(record: &Value) -> Option<String> {
    // shared-dag/v1 (phase 10.1B): stream the same bytes from the table.
    if let Some(obj) = record.as_object().filter(|o| o.contains_key("expr_nodes")) {
        use crate::domain::shared_expr::{write_decl_identity, Sha256Writer};
        let mut w = Sha256Writer(sha2::Sha256::new(), 0);
        write_decl_identity(obj, &mut w).ok()??;
        use sha2::Digest;
        return Some(w.0.finalize().iter().map(|b| format!("{b:02x}")).collect());
    }
    let kind = record.get("kind").and_then(Value::as_str)?;
    let levels = record.get("level_params").and_then(Value::as_array).map(Vec::len)?;
    let ty = record.get("type_tree")?;
    let mut parts = vec![
        Value::from("decl-identity/v1"),
        Value::from(kind),
        Value::from(levels as u64),
        record.get("safety").cloned().unwrap_or(Value::Null),
        ty.clone(),
    ];
    if kind != "theorem" {
        let has_value = matches!(kind, "def" | "opaque");
        if has_value {
            if record.get("body_status").and_then(Value::as_str) != Some("extracted") {
                return None;
            }
            parts.push(record.get("body_tree")?.clone());
        }
        parts.push(record.get("extra").cloned().unwrap_or(Value::Null));
    }
    let text = serde_json::to_string(&Value::Array(parts)).ok()?;
    Some(crate::domain::accounting::sha256_hex(text.as_bytes()))
}

/// Outcome of binding one replay candidate's dependency closure.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureBinding {
    pub name: String,
    /// Declarations compared (in the corpus and in the replay environment).
    pub compared: usize,
    /// Constants reached outside every non-toolchain loaded module.
    pub toolchain_constants: usize,
    /// Auxiliary declarations bound through their module's identical shards.
    #[serde(default)]
    pub artifact_bound: usize,
    pub mismatches: Vec<String>,
}

/// Walk `root`'s dependency closure in the replay environment's export
/// (`fresh`, every non-toolchain loaded module, internal names included)
/// and compare each reached declaration with the corpus record of the same
/// name. A name absent from `fresh` belongs to a toolchain module (the
/// caller checked every non-toolchain loaded module was exported). Theorems
/// contribute their type dependencies only (proof irrelevance).
pub fn bind_closure(
    root: &str,
    corpus: &BTreeMap<&str, Option<String>>,
    fresh: &BTreeMap<String, Value>,
) -> ClosureBinding {
    bind_closure_with(root, corpus, fresh, &BTreeSet::new())
}

/// [`bind_closure`], plus artifact-level binding (phase 10.1C): an auxiliary
/// declaration (`_proof_1`, `match_2`, ... which the corpus export policy
/// leaves out) reached in the replay environment is bound when its module's
/// shards in the replay environment are byte-identical (SHA-256) to the shards
/// the corpus was exported from (`artifact_bound_modules`): then every
/// declaration of that module, the auxiliary ones included, is the corpus's.
/// A user-named declaration missing from the corpus stays a mismatch.
pub fn bind_closure_with(
    root: &str,
    corpus: &BTreeMap<&str, Option<String>>,
    fresh: &BTreeMap<String, Value>,
    artifact_bound_modules: &BTreeSet<String>,
) -> ClosureBinding {
    let mut out = ClosureBinding {
        name: root.to_owned(),
        compared: 0,
        toolchain_constants: 0,
        artifact_bound: 0,
        mismatches: Vec::new(),
    };
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![root.to_owned()];
    while let Some(n) = stack.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(rec) = fresh.get(&n) else {
            if n == root {
                out.mismatches.push(format!("{n}: not in the replay environment's export"));
            } else {
                out.toolchain_constants += 1;
            }
            continue;
        };
        let here = decl_identity(rec);
        let rec_module = rec.get("module").and_then(Value::as_str).unwrap_or("");
        match corpus.get(n.as_str()) {
            None if is_auxiliary_name(&n) && artifact_bound_modules.contains(rec_module) => out.artifact_bound += 1,
            None => out.mismatches.push(format!("{n}: reached in the replay environment but has no corpus record")),
            Some(None) => out.mismatches.push(format!("{n}: corpus record lacks the parts its identity needs")),
            Some(Some(id)) if here.as_deref() != Some(id.as_str()) => {
                out.mismatches.push(format!("{n}: replay environment differs from the exported record"));
            }
            Some(Some(_)) => out.compared += 1,
        }
        let theorem = rec.get("kind").and_then(Value::as_str) == Some("theorem");
        let field = if theorem { "deps_type" } else { "deps_direct" };
        let complete = theorem
            || matches!(rec.get("deps_value_status").and_then(Value::as_str), Some("complete" | "not-applicable"));
        if !complete {
            out.mismatches.push(format!("{n}: replay environment's dependency list incomplete"));
            continue;
        }
        match rec.get(field).and_then(Value::as_array) {
            Some(deps) => {
                for d in deps {
                    match d.as_str() {
                        Some(s) => stack.push(s.to_owned()),
                        None => out.mismatches.push(format!("{n}: malformed dependency")),
                    }
                }
            }
            None => out.mismatches.push(format!("{n}: no {field} in the replay environment's export")),
        }
    }
    out
}

#[cfg(test)]
mod binding_tests {
    use super::*;
    use serde_json::json;

    fn rec(name: &str, kind: &str, body: Value, deps: &[&str]) -> Value {
        json!({"name": name, "kind": kind, "level_params": [], "safety": "safe",
               "type_tree": ["c", [null, "Nat"], []], "body_status": "extracted", "body_tree": body,
               "deps_direct": deps, "deps_type": ["Nat"], "deps_value_status": "complete"})
    }

    #[test]
    fn changed_upstream_value_is_a_mismatch() {
        let exported = rec("up", "def", json!(["lit", 1]), &[]);
        let replayed = rec("up", "def", json!(["lit", 0]), &[]);
        let left = rec("left", "def", json!(["c", [null, "up"], []]), &["up", "Nat"]);
        let ids: Vec<(String, Option<String>)> =
            vec![("left".into(), decl_identity(&left)), ("up".into(), decl_identity(&exported))];
        let corpus: BTreeMap<&str, Option<String>> = ids.iter().map(|(n, i)| (n.as_str(), i.clone())).collect();
        let fresh: BTreeMap<String, Value> =
            [("left".to_owned(), left.clone()), ("up".to_owned(), replayed)].into_iter().collect();
        let b = bind_closure("left", &corpus, &fresh);
        assert_eq!(b.mismatches.len(), 1, "{:?}", b.mismatches);
        assert!(b.mismatches[0].starts_with("up:"));
        let fresh_ok: BTreeMap<String, Value> =
            [("left".to_owned(), left), ("up".to_owned(), exported)].into_iter().collect();
        let ok = bind_closure("left", &corpus, &fresh_ok);
        assert!(ok.mismatches.is_empty());
        assert_eq!((ok.compared, ok.toolchain_constants), (2, 1));
    }

    #[test]
    fn theorem_proofs_are_not_compared_but_defs_without_value_are_refused() {
        let a = rec("t", "theorem", json!(["lit", 1]), &["x"]);
        let b = rec("t", "theorem", json!(["lit", 2]), &["y"]);
        assert_eq!(decl_identity(&a), decl_identity(&b));
        let mut d = rec("d", "def", json!(["lit", 1]), &[]);
        d["body_status"] = json!("omitted");
        assert_eq!(decl_identity(&d), None);
    }

    #[test]
    fn strip_ranges_removes_exact_spans() {
        let text = "a\ntheorem x : True := trivial\nb é\nc\n";
        let r = SourceRange { start_line: 2, start_col: 0, end_line: 2, end_col: 27 };
        assert_eq!(strip_ranges(text, &[r]).unwrap(), "a\n\nb é\nc\n");
        let r2 = SourceRange { start_line: 3, start_col: 2, end_line: 4, end_col: 1 };
        assert_eq!(strip_ranges(text, &[r2]).unwrap(), "a\ntheorem x : True := trivial\nb \n");
        let off = SourceRange { start_line: 9, start_col: 0, end_line: 9, end_col: 1 };
        assert!(strip_ranges(text, &[off]).is_err());
        assert!(strip_ranges(text, &[r, SourceRange { start_line: 2, start_col: 5, end_line: 3, end_col: 0 }]).is_err());
    }
}
