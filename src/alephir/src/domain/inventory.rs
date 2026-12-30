//! Inventory computational core, ported from the Python reference in
//! `omega_engine/alephir/aleph_ir/inventory.py` and the git-tree
//! manifest core of `omega_engine/alephir/aleph_ir/converge.py`.
//!
//! AuthorityEffect: None. Fingerprints here are invalidation indexes,
//! not certificates and not proof; completeness is the explicit
//! `status`/`reasons` readout, never a bit hidden in a digest.
//!
//! Pure domain module: zero subprocess (`Command`) or filesystem I/O.
//! Git subprocess scanning lives in `infrastructure::tree_scanner`.

use crate::domain::expr::sha256_hex;
use crate::outcome::{EngineError, RefusalReason};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::PathBuf;

/// Preimage version. A different string is a different fingerprint
/// meaning. Mirrors `DEPENDENCY_FINGERPRINT_VERSION` in inventory.py.
pub const DEPENDENCY_FINGERPRINT_VERSION: &str = "dep-fp/v1";

/// Split a Lean module name on dots outside `«quoted»` components.
///
/// `A.«B.C»` is `["A", "B.C"]`. `A.B.C` is `["A", "B", "C"]`.
/// Optional quotes around a plain identifier are not a separate
/// component. Exact port of `module_components`.
pub fn module_components(name: &str) -> Vec<String> {
    let mut parts: Vec<String> = Vec::new();
    let mut current = String::new();
    let mut quoted = false;
    for ch in name.chars() {
        if ch == '«' && !quoted {
            quoted = true;
            continue;
        }
        if ch == '»' && quoted {
            quoted = false;
            continue;
        }
        if ch == '.' && !quoted {
            if !current.is_empty() {
                parts.push(std::mem::take(&mut current));
            }
            continue;
        }
        current.push(ch);
    }
    if !current.is_empty() {
        parts.push(current);
    }
    parts
}

fn is_plain_component(part: &str) -> bool {
    !part.is_empty()
        && part
            .chars()
            .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '\'')
}

/// Canonical display. Plain identifiers stay bare. Any other component
/// is quoted, so the display parses back to the same components.
/// Exact port of `display_module`.
pub fn display_module(components: &[String]) -> String {
    components
        .iter()
        .map(|part| {
            if is_plain_component(part) {
                part.clone()
            } else {
                format!("«{part}»")
            }
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// Path components of a module file. Dots inside a filename stay in
/// that component. Only a trailing `.lean` suffix is removed.
/// Exact port of `components_from_relpath`.
pub fn components_from_relpath(relpath: &str) -> Vec<String> {
    let norm = relpath.replace('\\', "/");
    let norm = norm.strip_suffix(".lean").unwrap_or(&norm);
    norm.split('/')
        .filter(|part| !part.is_empty() && *part != ".")
        .map(str::to_owned)
        .collect()
}

/// Module display for a path relative to the Lean module root.
/// Exact port of `module_of`.
pub fn module_of(relpath: &str) -> String {
    display_module(&components_from_relpath(relpath))
}

/// Identity key for closure lookup.
/// Exact port of `canon_module`.
pub fn canon_module(name: &str) -> String {
    display_module(&module_components(name))
}

/// `h(v) = H(version, s(v), sort{(u, h(u))})`.
///
/// Exact port of `dependency_fingerprint`; digests are byte-identical
/// to the Python reference.
pub fn dependency_fingerprint(source_digest: &str, children: &[(String, String)]) -> String {
    let mut sorted: Vec<&(String, String)> = children.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut lines: Vec<String> = vec![
        DEPENDENCY_FINGERPRINT_VERSION.to_owned(),
        source_digest.to_owned(),
    ];
    for (name, child) in sorted {
        lines.push(format!("{name}\t{child}"));
    }
    sha256_hex(lines.join("\n").as_bytes())
}

/// One node in a dependency graph.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct FingerprintNode {
    pub source_digest: String,
    #[serde(default)]
    pub edges: Vec<(String, String, Option<String>)>,
    #[serde(default = "default_true")]
    pub certifiable: bool,
    #[serde(default)]
    pub incomplete_reasons: Vec<String>,
}

fn default_true() -> bool {
    true
}

impl FingerprintNode {
    pub fn new(source_digest: impl Into<String>) -> Self {
        Self {
            source_digest: source_digest.into(),
            edges: Vec::new(),
            certifiable: true,
            incomplete_reasons: Vec::new(),
        }
    }
}

/// Mirrors `FingerprintValue`. `certificate` is the fingerprint only
/// when `status` is `complete`; otherwise empty.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct FingerprintValue {
    pub fingerprint: String,
    pub certificate: String,
    pub status: String,
    pub reasons: Vec<String>,
}

/// Mirrors `FingerprintGraphResult`.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct FingerprintGraphResult {
    pub values: BTreeMap<String, FingerprintValue>,
    pub edge_visits: usize,
    pub node_computations: usize,
    pub unresolved_evaluations: usize,
    pub computations_per_node: BTreeMap<String, usize>,
}

/// Iterative Tarjan strongly connected components. Exact port of
/// `_tarjan`; `succ` returns successor ids in recorded edge order.
pub fn tarjan(
    nodes: &[String],
    succ: &dyn Fn(&str) -> Vec<String>,
) -> Result<Vec<Vec<String>>, EngineError> {
    let mut index = 0usize;
    let mut stack: Vec<String> = Vec::new();
    let mut onstack: HashSet<String> = HashSet::new();
    let mut indices: HashMap<String, usize> = HashMap::new();
    let mut lowlink: HashMap<String, usize> = HashMap::new();
    let mut sccs: Vec<Vec<String>> = Vec::new();
    let mut work: Vec<(String, Vec<String>, usize)> = Vec::new();

    for start in nodes {
        if indices.contains_key(start) {
            continue;
        }
        indices.insert(start.clone(), index);
        lowlink.insert(start.clone(), index);
        index += 1;
        stack.push(start.clone());
        onstack.insert(start.clone());
        work.push((start.clone(), succ(start), 0));
        while let Some((node, children, pos)) = work.last_mut() {
            if *pos >= children.len() {
                let node = node.clone();
                work.pop();
                let node_low = lowlink
                    .get(&node)
                    .copied()
                    .ok_or_else(|| EngineError::new("tarjan-missing-lowlink", &node))?;
                let node_idx = indices
                    .get(&node)
                    .copied()
                    .ok_or_else(|| EngineError::new("tarjan-missing-index", &node))?;
                if node_low == node_idx {
                    let mut comp = Vec::new();
                    loop {
                        let popped = stack.pop().ok_or_else(|| {
                            EngineError::new("tarjan-stack-underflow", "tarjan stack underflow")
                        })?;
                        onstack.remove(&popped);
                        let done = popped == node;
                        comp.push(popped);
                        if done {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some((parent, _, _)) = work.last() {
                    let parent = parent.clone();
                    let parent_low = lowlink
                        .get(&parent)
                        .copied()
                        .ok_or_else(|| EngineError::new("tarjan-missing-lowlink", &parent))?;
                    lowlink.insert(parent, parent_low.min(node_low));
                }
                continue;
            }
            let nxt = children[*pos].clone();
            *pos += 1;
            let node = node.clone();
            if !indices.contains_key(&nxt) {
                indices.insert(nxt.clone(), index);
                lowlink.insert(nxt.clone(), index);
                index += 1;
                stack.push(nxt.clone());
                onstack.insert(nxt.clone());
                let nxt_succ = succ(&nxt);
                work.push((nxt, nxt_succ, 0));
            } else if onstack.contains(&nxt) {
                let node_low = lowlink
                    .get(&node)
                    .copied()
                    .ok_or_else(|| EngineError::new("tarjan-missing-lowlink", &node))?;
                let nxt_idx = indices
                    .get(&nxt)
                    .copied()
                    .ok_or_else(|| EngineError::new("tarjan-missing-index", &nxt))?;
                lowlink.insert(node, node_low.min(nxt_idx));
            }
        }
    }
    Ok(sccs)
}

/// Memoized fingerprints for `nodes`. Exact port of
/// `fingerprint_dependencies`.
pub fn fingerprint_dependencies(
    nodes: &BTreeMap<String, FingerprintNode>,
) -> Result<FingerprintGraphResult, EngineError> {
    let resolved_targets = |node_id: &str| -> Vec<String> {
        let mut out = Vec::new();
        let Some(node) = nodes.get(node_id) else {
            return out;
        };
        for (_name, status, target) in &node.edges {
            if status == "resolved" {
                if let Some(target) = target {
                    if nodes.contains_key(target) {
                        out.push(target.clone());
                    }
                }
            }
        }
        out
    };

    let node_ids: Vec<String> = nodes.keys().cloned().collect();
    let sccs = tarjan(&node_ids, &resolved_targets)?;
    let mut component_of: HashMap<String, usize> = HashMap::new();
    for (idx, comp) in sccs.iter().enumerate() {
        for node_id in comp {
            component_of.insert(node_id.clone(), idx);
        }
    }
    let mut internal: Vec<bool> = Vec::with_capacity(sccs.len());
    for comp in &sccs {
        let members: HashSet<&str> = comp.iter().map(String::as_str).collect();
        let self_loop = comp.iter().any(|node_id| {
            nodes.get(node_id).is_some_and(|node| {
                node.edges.iter().any(|(_name, status, target)| {
                    status == "resolved"
                        && target
                            .as_deref()
                            .is_some_and(|t| members.contains(t) && nodes.contains_key(t))
                })
            })
        });
        internal.push(comp.len() > 1 || self_loop);
    }

    let mut indegree = vec![0usize; sccs.len()];
    let mut followers: Vec<Vec<usize>> = vec![Vec::new(); sccs.len()];
    for (idx, comp) in sccs.iter().enumerate() {
        let mut seen: HashSet<usize> = HashSet::new();
        for node_id in comp {
            for target in resolved_targets(node_id) {
                let Some(&other) = component_of.get(&target) else {
                    return Err(EngineError::new(
                        "tarjan-missing-component",
                        format!("missing component for target {target}"),
                    ));
                };
                if other != idx && seen.insert(other) {
                    indegree[idx] += 1;
                    followers[other].push(idx);
                }
            }
        }
    }
    let mut ready: Vec<usize> = (0..sccs.len()).filter(|&i| indegree[i] == 0).collect();
    let mut order: Vec<usize> = Vec::new();
    while let Some(idx) = ready.pop() {
        order.push(idx);
        for &nxt in &followers[idx] {
            indegree[nxt] -= 1;
            if indegree[nxt] == 0 {
                ready.push(nxt);
            }
        }
    }
    if order.len() != sccs.len() {
        return Err(EngineError::new(
            "tarjan-incomplete-order",
            "dependency component order is incomplete",
        ));
    }

    let mut unresolved_cache: HashMap<(String, String), String> = HashMap::new();
    let mut unresolved_evaluations = 0usize;
    let mut values: BTreeMap<String, FingerprintValue> = BTreeMap::new();
    let mut edge_visits = 0usize;
    let mut computations: BTreeMap<String, usize> =
        nodes.keys().map(|id| (id.clone(), 0)).collect();

    fn unresolved_marker(
        cache: &mut HashMap<(String, String), String>,
        evaluations: &mut usize,
        name: &str,
        status: &str,
    ) -> String {
        let key = (name.to_owned(), status.to_owned());
        if let Some(hit) = cache.get(&key) {
            return hit.clone();
        }
        let marker = dependency_fingerprint(&format!("unresolved:{status}:{name}"), &[]);
        *evaluations += 1;
        cache.insert(key, marker.clone());
        marker
    }

    fn assign(
        nodes: &BTreeMap<String, FingerprintNode>,
        values: &mut BTreeMap<String, FingerprintValue>,
        computations: &mut BTreeMap<String, usize>,
        node_id: &str,
        fingerprint: String,
        reasons: &[String],
    ) -> Result<(), EngineError> {
        let count = computations
            .get_mut(node_id)
            .ok_or_else(|| EngineError::new("missing-node", format!("unknown node {node_id}")))?;
        *count += 1;
        let node = nodes
            .get(node_id)
            .ok_or_else(|| EngineError::new("missing-node", format!("unknown node {node_id}")))?;
        let mut ordered: BTreeSet<String> = reasons.iter().cloned().collect();
        ordered.extend(node.incomplete_reasons.iter().cloned());
        if !node.certifiable {
            ordered.insert("not-certifiable".to_owned());
        }
        if !ordered.is_empty() {
            values.insert(
                node_id.to_owned(),
                FingerprintValue {
                    fingerprint,
                    certificate: String::new(),
                    status: "incomplete".to_owned(),
                    reasons: ordered.into_iter().collect(),
                },
            );
        } else {
            values.insert(
                node_id.to_owned(),
                FingerprintValue {
                    certificate: fingerprint.clone(),
                    fingerprint,
                    status: "complete".to_owned(),
                    reasons: Vec::new(),
                },
            );
        }
        Ok(())
    }

    for idx in order {
        let comp = &sccs[idx];
        if internal[idx] {
            let mut members: Vec<String> = comp.clone();
            members.sort();
            let mut payload = String::from("cycle\n");
            let mut member_lines = Vec::with_capacity(members.len());
            for node_id in &members {
                let node = nodes.get(node_id).ok_or_else(|| {
                    EngineError::new("missing-node", format!("unknown node {node_id}"))
                })?;
                member_lines.push(format!("{node_id}\t{}", node.source_digest));
            }
            payload.push_str(&member_lines.join("\n"));

            let member_set: HashSet<&str> = comp.iter().map(String::as_str).collect();
            let mut outgoing: Vec<(String, String)> = Vec::new();
            for node_id in &members {
                let node = nodes.get(node_id).ok_or_else(|| {
                    EngineError::new("missing-node", format!("unknown node {node_id}"))
                })?;
                for (name, status, target) in &node.edges {
                    edge_visits += 1;
                    if status == "resolved"
                        && target.as_deref().is_some_and(|t| member_set.contains(t))
                    {
                        continue;
                    }
                    if status == "resolved" {
                        if let Some(target_id) = target.as_deref() {
                            if let Some(target_val) = values.get(target_id) {
                                outgoing.push((name.clone(), target_val.fingerprint.clone()));
                                continue;
                            }
                        }
                    }
                    let mark = if status.is_empty() {
                        "unresolved"
                    } else {
                        status
                    };
                    let marker = unresolved_marker(
                        &mut unresolved_cache,
                        &mut unresolved_evaluations,
                        name,
                        mark,
                    );
                    outgoing.push((name.clone(), marker));
                }
            }
            let fingerprint = dependency_fingerprint(&payload, &outgoing);
            for node_id in comp {
                assign(
                    nodes,
                    &mut values,
                    &mut computations,
                    node_id,
                    fingerprint.clone(),
                    &["cycle".to_owned()],
                )?;
            }
            continue;
        }

        let node_id = comp
            .first()
            .ok_or_else(|| EngineError::new("tarjan-empty-component", "SCC component was empty"))?;
        let node = nodes
            .get(node_id)
            .ok_or_else(|| EngineError::new("missing-node", format!("unknown node {node_id}")))?;
        let mut children: Vec<(String, String)> = Vec::new();
        let mut reasons: Vec<String> = Vec::new();
        for (name, status, target) in &node.edges {
            edge_visits += 1;
            if status == "resolved" {
                if let Some(target_id) = target.as_deref() {
                    if let Some(child) = values.get(target_id) {
                        children.push((name.clone(), child.fingerprint.clone()));
                        if child.status != "complete" {
                            reasons.push(format!("dependency:{name}"));
                        }
                        continue;
                    }
                }
            }
            let mark = if status.is_empty() {
                "unresolved"
            } else {
                status
            };
            let marker = unresolved_marker(
                &mut unresolved_cache,
                &mut unresolved_evaluations,
                name,
                mark,
            );
            children.push((name.clone(), marker));
            reasons.push(format!("{mark}:{name}"));
        }
        let fingerprint = dependency_fingerprint(&node.source_digest, &children);
        assign(
            nodes,
            &mut values,
            &mut computations,
            node_id,
            fingerprint,
            &reasons,
        )?;
    }

    Ok(FingerprintGraphResult {
        values,
        edge_visits,
        node_computations: computations.values().sum(),
        unresolved_evaluations,
        computations_per_node: computations,
    })
}

/// Artifact reuse is exploratory unless package and dependency build
/// evidence are both present. Compiler version plus the immediate
/// source digest never upgrades that by itself.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct ArtifactReuse {
    pub reuse: bool,
    pub provenance: String,
    pub reasons: Vec<String>,
}

impl ArtifactReuse {
    pub fn new(reuse: bool, provenance: &str, reasons: Vec<String>) -> Result<Self, RefusalReason> {
        if !matches!(provenance, "refused" | "exploratory" | "verified") {
            return Err(RefusalReason::invalid_reuse_contract(format!(
                "unknown provenance {provenance:?}"
            )));
        }
        if provenance == "refused" && reuse {
            return Err(RefusalReason::invalid_reuse_contract(
                "a refused artifact is not reused",
            ));
        }
        if provenance == "verified" && !reasons.is_empty() {
            return Err(RefusalReason::invalid_reuse_contract(
                "verified provenance cannot carry incomplete reasons",
            ));
        }
        if provenance != "verified" && reasons.is_empty() {
            return Err(RefusalReason::invalid_reuse_contract(format!(
                "{provenance} provenance requires reasons"
            )));
        }
        Ok(Self {
            reuse,
            provenance: provenance.to_owned(),
            reasons,
        })
    }
}

/// One dependency build row as read by `decide_artifact_reuse`.
#[derive(Clone, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
pub struct DependencyBuild {
    #[serde(default)]
    pub module: Option<String>,
    #[serde(default)]
    pub compile_status: Option<String>,
    #[serde(default)]
    pub closure_status: Option<String>,
    #[serde(default)]
    pub package: Option<String>,
    #[serde(default)]
    pub import_closure_digest: Option<String>,
}

/// Inputs to `decide_artifact_reuse`, keyword-for-keyword.
#[derive(Clone, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
pub struct ReuseInputs {
    #[serde(default)]
    pub compiler_version: String,
    #[serde(default)]
    pub source_digest: String,
    #[serde(default)]
    pub artifact_compiler: String,
    #[serde(default)]
    pub artifact_source_digest: String,
    #[serde(default)]
    pub package: String,
    #[serde(default)]
    pub closure_status: String,
    #[serde(default)]
    pub dependency_builds: Vec<Option<DependencyBuild>>,
}

/// Decide whether an existing artifact may be read. Exact port of
/// `decide_artifact_reuse`.
pub fn decide_artifact_reuse(inputs: &ReuseInputs) -> Result<ArtifactReuse, RefusalReason> {
    let mut refused: Vec<String> = Vec::new();
    if inputs.artifact_compiler != inputs.compiler_version || inputs.compiler_version.is_empty() {
        refused.push("compiler-mismatch".to_owned());
    }
    if inputs.artifact_source_digest != inputs.source_digest || inputs.source_digest.is_empty() {
        refused.push("source-digest-mismatch".to_owned());
    }
    if !refused.is_empty() {
        return ArtifactReuse::new(false, "refused", refused);
    }
    let mut incomplete: Vec<String> = Vec::new();
    if inputs.package.is_empty() {
        incomplete.push("package-absent".to_owned());
    }
    if inputs.closure_status != "complete" {
        incomplete.push("closure-incomplete".to_owned());
    }
    if inputs.dependency_builds.is_empty() {
        incomplete.push("dependency-builds-absent".to_owned());
    } else {
        for (index, dep) in inputs.dependency_builds.iter().enumerate() {
            let Some(dep) = dep else {
                incomplete.push(format!("dependency-unreadable:{index}"));
                continue;
            };
            let label = dep
                .module
                .clone()
                .filter(|m| !m.is_empty())
                .unwrap_or_else(|| index.to_string());
            if dep.compile_status.as_deref() != Some("ok") {
                incomplete.push(format!("dependency-compile:{label}"));
            }
            if dep.closure_status.as_deref() != Some("complete") {
                incomplete.push(format!("dependency-closure:{label}"));
            }
            if dep.package.as_deref().is_none_or(str::is_empty) {
                incomplete.push(format!("dependency-package:{label}"));
            }
            if dep
                .import_closure_digest
                .as_deref()
                .is_none_or(str::is_empty)
            {
                incomplete.push(format!("dependency-fingerprint:{label}"));
            }
        }
    }
    if !incomplete.is_empty() {
        return ArtifactReuse::new(true, "exploratory", incomplete);
    }
    ArtifactReuse::new(true, "verified", Vec::new())
}

/// Summary returned by `inventory_tree`, mirroring converge.py.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct TreeInventory {
    pub revision: String,
    pub sources: usize,
    pub locations: BTreeMap<String, usize>,
}

pub fn location_of(path: &str) -> String {
    let parts: Vec<&str> = path.split('/').collect();
    if parts.len() >= 2 && parts[0] == "fm" && parts[1] == "lean" {
        let take = if parts.len() >= 3 && parts[2] == "External" {
            4
        } else {
            3
        };
        parts[..take.min(parts.len())].join("/")
    } else {
        parts[0].to_owned()
    }
}

/// Python `json.dumps` string escaping with `ensure_ascii=True`
/// (the converge.py manifest default), so manifest bytes match the
/// Python reference exactly, including `\uXXXX` for non-ASCII.
pub fn python_json_string(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            ch if (ch as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", ch as u32)),
            ch if (ch as u32) < 0x7f => out.push(ch),
            ch => {
                let mut buf = [0u16; 2];
                for unit in ch.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
    out
}

/// Pure parser/formatter for raw `git ls-tree -rz` output bytes.
/// Keeps Tarjan/manifest construction testable without spawning `git`.
pub fn parse_git_tree_records(
    oid: &str,
    stdout: &[u8],
) -> Result<(String, TreeInventory), EngineError> {
    if !stdout.is_empty() && !stdout.ends_with(b"\0") {
        return Err(EngineError::new(
            "malformed-git-tree",
            "unterminated Git tree record",
        ));
    }
    let mut manifest = String::new();
    let mut locations: BTreeMap<String, usize> = BTreeMap::new();
    for record in stdout.split(|b| *b == 0) {
        if record.is_empty() {
            continue;
        }
        let tab = record
            .iter()
            .position(|b| *b == b'\t')
            .ok_or_else(|| EngineError::new("malformed-git-tree", "malformed Git tree record"))?;
        let (meta, raw_path) = record.split_at(tab);
        let raw_path = &raw_path[1..];
        let path = std::str::from_utf8(raw_path).map_err(|_| {
            EngineError::new(
                "invalid-utf8-path",
                "non-UTF-8 path in Git tree (Python surrogateescape fenced)",
            )
        })?;
        let meta = std::str::from_utf8(meta)
            .map_err(|_| EngineError::new("malformed-git-tree", "malformed Git tree record"))?;
        let mut fields = meta.split_whitespace();
        let _mode = fields.next();
        let kind = fields.next().unwrap_or("");
        let blob = fields.next().unwrap_or("");
        if kind != "blob" || !path.ends_with(".lean") {
            continue;
        }
        let location = location_of(path);
        *locations.entry(location.clone()).or_insert(0) += 1;
        manifest.push_str(&format!(
            "{{\"revision\": {}, \"path\": {}, \"blob\": {}, \"location\": {}, \"status\": \"SOURCE_INVENTORIED\"}}\n",
            python_json_string(oid),
            python_json_string(path),
            python_json_string(blob),
            python_json_string(&location),
        ));
    }
    let summary = TreeInventory {
        revision: oid.to_owned(),
        sources: locations.values().sum(),
        locations,
    };
    Ok((manifest, summary))
}

/// Default output manifest path helper for CLI parity with converge.py.
pub fn tree_out_path(raw: &str) -> PathBuf {
    PathBuf::from(raw)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(digest: &str, edges: Vec<(String, String, Option<String>)>) -> FingerprintNode {
        FingerprintNode {
            source_digest: digest.to_owned(),
            edges,
            certifiable: true,
            incomplete_reasons: Vec::new(),
        }
    }

    fn edge(name: &str, status: &str, target: Option<&str>) -> (String, String, Option<String>) {
        (
            name.to_owned(),
            status.to_owned(),
            target.map(str::to_owned),
        )
    }

    #[test]
    fn canon_keeps_quoted_dot_distinct_and_unquotes_plain() {
        assert_eq!(canon_module("A.«B.C»"), "A.«B.C»");
        assert_eq!(canon_module("A.B.C"), "A.B.C");
        assert_ne!(canon_module("A.«B.C»"), canon_module("A.B.C"));
        assert_eq!(canon_module("A.«B»"), "A.B");
        assert_eq!(canon_module("Aleph.«foo-bar»"), "Aleph.«foo-bar»");
        assert_eq!(module_of("Aleph/foo-bar.lean"), "Aleph.«foo-bar»");
        assert_eq!(
            module_of("Aleph/0.8.1.0.0.FiniteReportIR.lean"),
            "Aleph.«0.8.1.0.0.FiniteReportIR»"
        );
    }

    #[test]
    fn fingerprint_preimage_is_versioned_and_sorted() {
        let a = dependency_fingerprint(
            "src",
            &[("B".into(), "hb".into()), ("A".into(), "ha".into())],
        );
        let b = dependency_fingerprint(
            "src",
            &[("A".into(), "ha".into()), ("B".into(), "hb".into())],
        );
        assert_eq!(a, b);
        assert_ne!(
            a,
            dependency_fingerprint(
                "src2",
                &[("A".into(), "ha".into()), ("B".into(), "hb".into())]
            )
        );
        assert_ne!(
            a,
            dependency_fingerprint(
                "src",
                &[("A".into(), "ha2".into()), ("B".into(), "hb".into())]
            )
        );
    }

    #[test]
    fn acyclic_graph_completes_and_counts_once() {
        let mut nodes = BTreeMap::new();
        nodes.insert(
            "a".into(),
            node("sa", vec![edge("B", "resolved", Some("b"))]),
        );
        nodes.insert("b".into(), node("sb", vec![]));
        let result = fingerprint_dependencies(&nodes).unwrap();
        assert_eq!(result.values["a"].status, "complete");
        assert_eq!(
            result.values["a"].certificate,
            result.values["a"].fingerprint
        );
        assert_eq!(result.edge_visits, 1);
        assert_eq!(result.node_computations, 2);
        assert_eq!(result.unresolved_evaluations, 0);
    }

    #[test]
    fn cycle_and_unresolved_stay_incomplete() {
        let mut nodes = BTreeMap::new();
        nodes.insert(
            "a".into(),
            node(
                "sa",
                vec![
                    edge("B", "resolved", Some("b")),
                    edge("Missing", "missing", None),
                ],
            ),
        );
        nodes.insert(
            "b".into(),
            node("sb", vec![edge("A", "resolved", Some("a"))]),
        );
        nodes.insert(
            "c".into(),
            node("sc", vec![edge("Missing", "missing", None)]),
        );
        let result = fingerprint_dependencies(&nodes).unwrap();
        assert_eq!(result.values["a"].status, "incomplete");
        assert_eq!(result.values["a"].reasons, vec!["cycle".to_owned()]);
        assert_eq!(
            result.values["a"].fingerprint,
            result.values["b"].fingerprint
        );
        assert_eq!(
            result.values["c"].reasons,
            vec!["missing:Missing".to_owned()]
        );
        assert_eq!(result.unresolved_evaluations, 1);
        assert_eq!(result.edge_visits, 4);
    }

    #[test]
    fn tarjan_scc_pure_condensation_and_self_loop_detection() {
        let mut nodes = BTreeMap::new();
        nodes.insert(
            "self".into(),
            node("s_self", vec![edge("Self", "resolved", Some("self"))]),
        );
        nodes.insert(
            "entry".into(),
            node("s_entry", vec![edge("Self", "resolved", Some("self"))]),
        );
        let result = fingerprint_dependencies(&nodes).unwrap();
        assert_eq!(result.values["self"].status, "incomplete");
        assert_eq!(result.values["self"].reasons, vec!["cycle".to_owned()]);
        assert_eq!(result.values["entry"].status, "incomplete");
        assert_eq!(
            result.values["entry"].reasons,
            vec!["dependency:Self".to_owned()]
        );
    }

    #[test]
    fn reuse_decision_refuses_then_explores_then_verifies_and_rejects_invalid_contract() {
        let base = ReuseInputs {
            compiler_version: "lean4.35.0".into(),
            source_digest: "s".into(),
            artifact_compiler: "lean4.35.0".into(),
            artifact_source_digest: "s".into(),
            package: "Aleph".into(),
            closure_status: "complete".into(),
            dependency_builds: vec![Some(DependencyBuild {
                module: Some("B".into()),
                compile_status: Some("ok".into()),
                closure_status: Some("complete".into()),
                package: Some("Aleph".into()),
                import_closure_digest: Some("fp".into()),
            })],
        };
        assert_eq!(decide_artifact_reuse(&base).unwrap().provenance, "verified");
        let mut exploratory = base.clone();
        exploratory.package = String::new();
        let decision = decide_artifact_reuse(&exploratory).unwrap();
        assert_eq!(decision.provenance, "exploratory");
        assert_eq!(decision.reasons, vec!["package-absent".to_owned()]);
        let mut refused = base;
        refused.artifact_compiler = "other".into();
        let decision = decide_artifact_reuse(&refused).unwrap();
        assert!(!decision.reuse);
        assert_eq!(decision.reasons, vec!["compiler-mismatch".to_owned()]);

        let invalid = ArtifactReuse::new(true, "refused", vec!["x".into()]);
        assert!(matches!(invalid, Err(r) if r.code == "invalid-reuse-contract"));
    }

    #[test]
    fn location_buckets_match_converge() {
        assert_eq!(location_of("fm/lean/Aleph/Foo.lean"), "fm/lean/Aleph");
        assert_eq!(
            location_of("fm/lean/External/Bar/Baz.lean"),
            "fm/lean/External/Bar"
        );
        assert_eq!(location_of("atlas/Foo.lean"), "atlas");
        assert_eq!(location_of("Top.lean"), "Top.lean");
    }

    #[test]
    fn parse_git_tree_records_filters_lean_blobs_without_spawning_git() {
        let raw = b"100644 blob aaa\tfm/lean/Aleph/Foo.lean\x00100644 blob bbb\tREADME.md\x00";
        let (manifest, summary) = parse_git_tree_records("deadbeef", raw).unwrap();
        assert_eq!(summary.revision, "deadbeef");
        assert_eq!(summary.sources, 1);
        assert_eq!(summary.locations.get("fm/lean/Aleph"), Some(&1));
        assert!(manifest.contains("\"path\": \"fm/lean/Aleph/Foo.lean\""));
        assert!(!manifest.contains("README.md"));

        let unterminated = b"100644 blob aaa\tfm/lean/Aleph/Foo.lean";
        assert!(parse_git_tree_records("deadbeef", unterminated).is_err());
    }
}
