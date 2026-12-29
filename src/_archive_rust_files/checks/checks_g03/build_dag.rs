//! Builder that re-registers part of `dag/derivation_dag.json` from fixed tables: the Lean
//! inventory, three admission bridges (OWE-14..16), DER-76..82, DER-86 and every TFQ node,
//! with their edges, and the derivation manuscript of each DER node.
//!
//! The tables are data in `dag/build_dag_inputs.json`; receipts and derivation papers are
//! read from the repository at run time.
//!
//! What it does to nodes it rebuilds: a node whose id is in the tables, or starts with
//! `TFQ-`, is dropped and written again from the tables, so any field edited by hand in the
//! DAG since (a correction note, an added check) is lost, except `artifacts.rust_modules`,
//! which is carried over from the existing node. Curated Chapter 1 nodes and modules
//! outside the receipt table are carried over. `rebuild_report` lists the nodes a run
//! would change, so a caller can see this before writing.

use crate::pyjson::J;
use crate::source::Source;
use crate::textscan::{find_phrase, find_phrases};
use codex_check_common::python_port::{map_check, map_kernel_source};
use std::collections::{HashMap, HashSet};

pub const DAG_REL: &str = "dag/derivation_dag.json";
pub const INPUTS_REL: &str = "dag/build_dag_inputs.json";

/// `re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")[:64].strip("_")`.
pub fn slugify(text: &str) -> String {
    let mut s = String::new();
    let mut gap = false;
    for c in text.to_lowercase().chars() {
        if c.is_ascii_lowercase() || c.is_ascii_digit() {
            if gap {
                s.push('_');
            }
            gap = false;
            s.push(c);
        } else {
            gap = true;
        }
    }
    if gap {
        s.push('_');
    }
    let s = s.trim_matches('_');
    let cut: String = s.chars().take(64).collect();
    cut.trim_matches('_').to_string()
}

/// Python `str.capitalize`: first character upper case, the rest lower case.
pub fn capitalize(word: &str) -> String {
    let mut it = word.chars();
    match it.next() {
        Some(first) => first.to_uppercase().chain(it.flat_map(|c| c.to_lowercase())).collect(),
        None => String::new(),
    }
}

/// Python `str.title`: each run of letters starts upper case and continues lower case.
pub fn title_case(text: &str) -> String {
    let mut out = String::new();
    let mut in_word = false;
    for c in text.chars() {
        if c.is_alphabetic() {
            if in_word {
                out.extend(c.to_lowercase());
            } else {
                out.extend(c.to_uppercase());
            }
            in_word = true;
        } else {
            out.push(c);
            in_word = false;
        }
    }
    out
}

fn dash_title(slug: &str) -> String {
    slug.split('-').map(capitalize).collect::<Vec<_>>().join(" ")
}

/// Replaces every Claim Hygiene term of the builder's word list by its listed replacement
/// (capitalised when the term was), and refuses a text that still holds one afterwards.
pub struct Hygiene {
    phrases: Vec<String>,
    replacements: HashMap<String, String>,
    default: String,
}

impl Hygiene {
    pub fn from_inputs(inputs: &J) -> Hygiene {
        Hygiene {
            phrases: inputs.g("hygiene_forbidden_phrases").items().iter().filter_map(|p| p.as_str().map(String::from)).collect(),
            replacements: inputs
                .g("hygiene_replacements")
                .items()
                .iter()
                .filter_map(|kv| Some((kv.items().first()?.as_str()?.to_string(), kv.items().get(1)?.as_str()?.to_string())))
                .collect(),
            default: inputs.g("hygiene_default_replacement").as_str().unwrap_or("established").to_string(),
        }
    }

    pub fn sanitize(&self, text: &str) -> Result<String, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut out = String::new();
        let mut at = 0;
        for (start, word) in find_phrases(text, &self.phrases) {
            out.extend(&chars[at..start]);
            let rep = self.replacements.get(&word.to_lowercase()).unwrap_or(&self.default);
            if word.chars().next().is_some_and(char::is_uppercase) {
                out.push_str(&capitalize(rep));
            } else {
                out.push_str(rep);
            }
            at = start + word.chars().count();
        }
        out.extend(&chars[at..]);
        if find_phrase(&out, &self.phrases).is_some() {
            return Err(format!("Unresolved forbidden word in: {out}"));
        }
        Ok(out)
    }
}

/// First `<field>:\s*"([^"]+)"` in `content`.
pub fn quoted_field(content: &str, field: &str) -> Option<String> {
    let key = format!("{field}:");
    let mut from = 0;
    while let Some(k) = content[from..].find(&key) {
        let after = &content[from + k + key.len()..];
        let trimmed = after.trim_start();
        if let Some(body) = trimmed.strip_prefix('"') {
            if let Some(end) = body.find('"') {
                if end > 0 {
                    return Some(body[..end].to_string());
                }
            }
        }
        from += k + 1;
    }
    None
}

/// The title of the first line `# TFQ-<digits>: <title>`, stripped.
pub fn tfq_heading(content: &str) -> Option<String> {
    for line in content.split('\n') {
        let Some(rest) = line.strip_prefix('#') else { continue };
        let trimmed = rest.trim_start();
        if trimmed.len() == rest.len() {
            continue;
        }
        let Some(rest) = trimmed.strip_prefix("TFQ-") else { continue };
        let digits = rest.chars().take_while(char::is_ascii_digit).count();
        if digits == 0 {
            continue;
        }
        let Some(title) = rest[digits..].strip_prefix(':') else { continue };
        if title.is_empty() {
            continue;
        }
        return Some(title.trim().to_string());
    }
    None
}

fn text<'a>(v: &'a J, key: &str) -> Result<&'a str, String> {
    v.g(key).as_str().ok_or_else(|| format!("build_dag inputs: missing string {key:?} in {}", v.dumps()))
}

fn edge(from: &str, to: &str, kind: &str, note: String) -> J {
    J::obj(vec![("from", J::s(from)), ("to", J::s(to)), ("kind", J::s(kind)), ("note", J::Str(note))])
}

struct Receipts<'a> {
    src: &'a Source,
    by_module: HashMap<&'a str, &'a J>,
}

impl Receipts<'_> {
    fn binding(&self, module: &str) -> Option<&J> {
        self.by_module.get(module)?.items().get(2)
    }

    fn name<'a>(&'a self, module: &'a str) -> &'a str {
        self.binding(module).and_then(|b| b.g("module").as_str()).unwrap_or(module)
    }

    /// (receipt path, receipt source, theorem names in receipt order).
    fn of(&self, module: &str) -> Result<(String, String, Vec<String>), String> {
        let rel = self.by_module.get(module).and_then(|row| row.items().get(1)).and_then(J::as_str)
            .ok_or_else(|| format!("no receipt registered for module {module}"))?;
        let data = J::parse(&self.src.read_text(rel)?).map_err(|e| format!("{rel}: {e}"))?;
        let source = self.binding(module).and_then(|b| b.g("source").as_str()).unwrap_or(text(&data, "source")?).to_string();
        let theorems = data.g("dependencies").members().iter().map(|(k, _)| k.clone()).collect();
        Ok((rel.to_string(), source, theorems))
    }
}

struct Chapter<'a> {
    id: &'a str,
    code: &'a str,
    uuid: &'a str,
    parents: Vec<String>,
    children: Vec<String>,
    stage: &'a str,
    claim_type: &'a str,
    layer: &'a str,
    title: String,
    statement: String,
    refs: [&'a str; 2],
    module: &'a str,
    python_module: &'a str,
    extra_checks: Vec<String>,
    lean_only: bool,
    doc_rel: String,
}

fn chapter_node(c: Chapter, receipts: &Receipts) -> Result<J, String> {
    let (rec_rel, source, theorems) = receipts.of(c.module)?;
    let root = receipts.src.root();
    let mut legacy = vec!["scripts/check_primitive_difference.py".to_string(), "scripts/check_wave2_and_po.py".to_string()];
    legacy.extend(c.extra_checks);
    let checks = if c.lean_only { Vec::new() } else { rust_checks_of(root, &legacy)? };
    // the input tables name the Python module a node was checked against; the node names its port
    let rust_module = if c.lean_only {
        None
    } else if c.python_module.starts_with("code/rust") {
        Some(c.python_module.to_string())
    } else {
        map_kernel_source(root, c.python_module)
    };
    let has_module = rust_module.is_some();
    let mut node = J::obj(vec![
        ("id", J::s(c.id)),
        ("code", J::s(c.code)),
        ("uuid", J::s(c.uuid)),
        ("parents", J::strs(&c.parents)),
        ("children", J::strs(&c.children)),
        ("stage", J::s(c.stage)),
        ("claim_type", J::s(c.claim_type)),
        ("bucket", J::s("DERIVED")),
        ("layer", J::s(c.layer)),
        ("status_detail", J::s(if c.lean_only { "LEAN4_VERIFIED" } else { "LEAN4_AND_RUST_VERIFIED" })),
        ("title", J::Str(c.title)),
        ("statement", J::Str(c.statement)),
        ("research_map_refs", J::strs(&c.refs)),
        ("holds_on", J::strs(&["S0_lean_core_host"])),
        ("defines_terms", J::Arr(Vec::new())),
        ("lean_module", J::s(receipts.name(c.module))),
        ("lean_theorems", J::strs(&theorems)),
        ("rust_module", rust_module.map(|m| J::Str(m)).unwrap_or(J::Null)),
        (
            "artifacts",
            J::obj(vec![
                ("lean_file", J::Str(source)),
                ("lean_module", J::s(receipts.name(c.module))),
                ("receipt_json", J::Str(rec_rel)),
                ("lean_theorems", J::strs(&theorems)),
                ("rust_checks", J::strs(&checks)),
                ("doc_refs", J::strs(&["dag/derivations/01_pregenesis/foundation_notes/research_map.md".to_string(), c.doc_rel])),
            ]),
        ),
    ]);
    // a module whose functions were not ported has no Rust module to name
    if !has_module {
        node.remove("rust_module");
    }
    Ok(node)
}

fn owe01_edge(nid: &str) -> J {
    edge("OWE-01", nid, "supplies_terms", format!("Node {nid} requires explicit admission(s) provided by OWE-01."))
}

fn ids(v: &J, key: &str) -> Vec<String> {
    v.items().iter().filter_map(|x| x.g(key).as_str().map(String::from)).collect()
}

fn list(v: &J) -> Vec<String> {
    v.items().iter().filter_map(|x| x.as_str().map(String::from)).collect()
}

const DER_86_STATEMENT: &str = "In fm/lean/Studies/OccurrenceLadder.lean: separates asserted difference, irreflexive difference, \
readout separation, recorded occurrence, and retained observable consequence across the EvModel \
witness schema, LogState reread dynamics, and ReceiptState event-time receipts. Establishes that \
possible witnessing reduces to irreflexivity via the identity readout (irrefl_iff_possibly_witnessed), \
per-pair weak decidability or locatedness suffices for constructive cotransitivity of readout apartness \
while cotransitivity of the identity readout on Prop is equivalent to weak excluded middle \
(apart_isApart_of_ne_dec, apart_isApart_of_located, id_readout_on_prop_isApart_iff_wem), occurrence is \
not decodable from (W, Q) and readout-only runs record nothing (occurrence_not_decodable_from_W_Q, \
second_occurrence_not_decodable_from_W_Q, readout_only_run_records_nothing), current separation under \
reread persists iff the new readout preserves separation on logged pairs \
(observable_retained_under_reread_iff, guarded_run_retains_observable), and event-time receipts persist \
across all subsequent runs while separating from present-day observability in both directions \
(witnessedAt_persists, observableNow_ne_witnessedAt, witnessedAt_ne_observableNow).";

/// The Lean inventory and the extension nodes and edges (wave 2, wave 1, milestone 4,
/// milestone 5, the 24 later modules, DER-86), built from the tables, receipts and papers.
pub fn wave2_and_po_extension(inputs: &J, src: &Source) -> Result<(Vec<J>, Vec<J>, Vec<J>), String> {
    let receipt_pairs = inputs.g("receipts").items();
    let mut by_module = HashMap::new();
    for pair in receipt_pairs {
        let module = pair.items().first().and_then(J::as_str).ok_or("receipt recipe needs a module")?;
        if by_module.insert(module, pair).is_some() {
            return Err(format!("duplicate receipt recipe for {module}"));
        }
    }
    let receipts = Receipts { src, by_module };
    let hygiene = Hygiene::from_inputs(inputs);

    let mut inventory = Vec::new();
    for pair in receipt_pairs {
        let module = pair.items()[0].as_str().unwrap();
        let rec_rel = pair.items().get(1).and_then(J::as_str).ok_or("receipt recipe needs a path")?;
        let rec = J::parse(&src.read_text(rec_rel)?).map_err(|e| format!("{rec_rel}: {e}"))?;
        let binding = receipts.binding(module);
        let mut entry = J::obj(vec![
            ("module", J::s(receipts.name(module))),
            ("source", binding.and_then(|b| b.get("source")).unwrap_or(rec.g("source")).clone()),
            ("receipt", J::s(rec_rel)),
            ("theorems_checked", rec.g("theorems_checked").clone()),
            ("allowed_axioms", rec.g("allowed_axioms").clone()),
        ]);
        if let Some(b) = binding {
            for field in ["scoped_project", "scoped_import_sources"] {
                if let Some(value) = b.get(field) {
                    entry.set(field, value.clone());
                }
            }
        }
        inventory.push(entry);
    }

    let mut nodes: Vec<J> = Vec::new();
    let mut edges: Vec<J> = Vec::new();
    let wdp_dir = "dag/derivations/06_wdp";
    let read_paper = |rel: &str| src.read_text(rel);
    let field = |content: &str, name: &str, rel: &str| {
        quoted_field(content, name).ok_or_else(|| format!("{rel}: no {name} field"))
    };

    // 1. Wave 2 canonical chapter nodes
    let w2_ids = list(inputs.g("wave2_ordered_node_ids"));
    let w1_specs = inputs.g("wave1_specs").items();
    let w1_ids = ids(inputs.g("wave1_specs"), "id");
    let mut wdp_files: Vec<String> = std::fs::read_dir(src.path(wdp_dir))
        .map_err(|e| format!("{wdp_dir}: {e}"))?
        .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect();
    wdp_files.sort();
    for (idx, nid) in w2_ids.iter().enumerate() {
        let num = nid.split('-').nth(1).unwrap_or("");
        let prefix = format!("tfq_{num}_");
        let file = wdp_files
            .iter()
            .find(|f| f.starts_with(&prefix) && f.ends_with(".md"))
            .ok_or_else(|| format!("no derivation paper {wdp_dir}/{prefix}*.md"))?;
        let doc_rel = format!("{wdp_dir}/{file}");
        let content = read_paper(&doc_rel)?;
        let (uuid, code) = (field(&content, "uuid", &doc_rel)?, field(&content, "code", &doc_rel)?);
        let module = field(&content, "lean_module", &doc_rel)?;
        // papers name the Rust port (`rust_oracle`); one whose oracle was never ported keeps `python_oracle`
        let oracle = field(&content, "rust_oracle", &doc_rel).or_else(|_| field(&content, "python_oracle", &doc_rel))?;
        let children = match w2_ids.get(idx + 1) {
            Some(next) => vec![next.clone()],
            None => vec![w1_ids[0].clone()],
        };
        let parents = vec![if idx == 0 { "DER-06".to_string() } else { w2_ids[idx - 1].clone() }];
        nodes.push(chapter_node(
            Chapter {
                lean_only: false,
                id: nid,
                code: &code,
                uuid: &uuid,
                parents,
                children,
                stage: "06_wdp",
                claim_type: "SOURCE_RECORD",
                layer: "6_WDP_CANONICAL_CHAPTER",
                title: text(inputs.g("wave2_titles"), nid)?.to_string(),
                statement: text(inputs.g("wave2_statements"), nid)?.to_string(),
                refs: ["N14", "RT-07"],
                module: &module,
                python_module: &oracle,
                extra_checks: Vec::new(),
                doc_rel,
            },
            &receipts,
        )?);
        edges.push(owe01_edge(nid));
        if idx == 0 {
            edges.push(edge("DER-06", nid, "derives", "Pointed relation apartness extends minimal separation regime.".into()));
        } else {
            let prev = &w2_ids[idx - 1];
            edges.push(edge(prev, nid, "derives", format!("Canonical progression derives {nid} from {prev}.")));
        }
    }

    // 2. Wave 1 WDP batch derivation nodes
    for (idx, spec) in w1_specs.iter().enumerate() {
        let nid = text(spec, "id")?;
        let parent = if idx == 0 { "TFQ-0557".to_string() } else { w1_ids[idx - 1].clone() };
        let children = w1_ids.get(idx + 1).cloned().into_iter().collect();
        let statement = hygiene.sanitize(&format!("{} {}", text(spec, "ctx")?, text(spec, "narrowest")?))?;
        nodes.push(chapter_node(
            Chapter {
                lean_only: matches!(spec.g("lean_only"), J::Bool(true)),
                id: nid,
                code: text(spec, "code")?,
                uuid: text(spec, "uuid")?,
                parents: vec![parent.clone()],
                children,
                stage: "06_wdp",
                claim_type: text(spec, "status")?,
                layer: "6_WDP_CANONICAL_CHAPTER",
                title: dash_title(text(spec, "title")?),
                statement,
                refs: ["N14", "RT-07"],
                module: text(spec, "lean_mod")?,
                python_module: text(spec, "py_mod")?,
                extra_checks: Vec::new(),
                doc_rel: format!("{wdp_dir}/{}", text(spec, "filename")?),
            },
            &receipts,
        )?);
        edges.push(owe01_edge(nid));
        let relation = spec.g("previous_relation").as_str().unwrap_or("derives");
        let note = if relation == "motivates_bridge" {
            format!("Wave 1 reading order connects {parent} to {nid}. These results have independent proof evidence.")
        } else {
            format!("Wave 1 WDP progression derives {nid} from {parent}.")
        };
        edges.push(edge(&parent, nid, relation, note));
    }

    // 3. Milestone 4 finite obstruction and gauge selection nodes
    let m4_dir = "dag/derivations/03_finite_obstruction";
    for p in inputs.g("m4_papers").items() {
        let nid = text(p, "id")?;
        let doc_rel = format!("{m4_dir}/{}", text(p, "filename")?);
        let content = read_paper(&doc_rel)?;
        let code = field(&content, "code", &doc_rel)?;
        let title = tfq_heading(&content).unwrap_or_else(|| title_case(&text(p, "title").unwrap_or("").replace('-', " ")));
        let parents: Vec<String> =
            list(p.g("parents")).into_iter().map(|par| if par == "TFQ-0002" { "DER-09".to_string() } else { par }).collect();
        let mut children = list(p.g("children"));
        if nid == "TFQ-0614" && !children.iter().any(|c| c == "TFQ-0615") {
            children.push("TFQ-0615".to_string());
        }
        nodes.push(chapter_node(
            Chapter {
                lean_only: false,
                id: nid,
                code: &code,
                uuid: text(p, "uuid")?,
                parents: parents.clone(),
                children,
                stage: "03_finite_obstruction",
                claim_type: text(p, "status")?,
                layer: "3_FINITE_OBSTRUCTION_AND_GAUGE",
                title,
                statement: text(p, "statement")?.to_string(),
                refs: ["N08", "RT-03"],
                module: text(p, "lean_module")?,
                python_module: text(p, "python_oracle")?,
                extra_checks: Vec::new(),
                doc_rel,
            },
            &receipts,
        )?);
        edges.push(owe01_edge(nid));
        for par in &parents {
            edges.push(edge(par, nid, "derives", format!("Finite obstruction progression derives {nid} from {par}.")));
        }
    }

    // 4. Milestone 5 WDP nodes
    let specs24 = inputs.g("new_24_specs").items();
    let ids_of_stage = |stage: &str| -> Vec<String> {
        specs24
            .iter()
            .filter(|s| s.g("stage").as_str() == Some(stage))
            .filter_map(|s| s.g("id").as_str().map(String::from))
            .collect()
    };
    let wdp_ext_ids = ids_of_stage("06_wdp");
    let po_ext_ids = ids_of_stage("03_finite_obstruction");
    let m5 = inputs.g("m5_papers").items();
    let m5_ids = ids(inputs.g("m5_papers"), "id");
    for (idx, p) in m5.iter().enumerate() {
        let nid = text(p, "id")?;
        let doc_rel = format!("{wdp_dir}/{}", text(p, "filename")?);
        let uuid = quoted_field(&read_paper(&doc_rel)?, "uuid").unwrap_or_default();
        let parent = if idx == 0 { "TFQ-0614".to_string() } else { m5_ids[idx - 1].clone() };
        let children = match m5_ids.get(idx + 1) {
            Some(next) => vec![next.clone()],
            None => vec![wdp_ext_ids[0].clone()],
        };
        nodes.push(chapter_node(
            Chapter {
                lean_only: false,
                id: nid,
                code: text(p, "code")?,
                uuid: &uuid,
                parents: vec![parent.clone()],
                children,
                stage: "06_wdp",
                claim_type: "SOURCE_RECORD",
                layer: "6_WDP_CANONICAL_CHAPTER",
                title: text(p, "title")?.to_string(),
                statement: text(p, "statement")?.to_string(),
                refs: ["N14", "RT-07"],
                module: text(p, "lean_module")?,
                python_module: text(p, "python_oracle")?,
                extra_checks: Vec::new(),
                doc_rel,
            },
            &receipts,
        )?);
        edges.push(owe01_edge(nid));
        edges.push(edge(&parent, nid, "derives", format!("Canonical progression derives {nid} from {parent}.")));
    }

    // 5. The 24 later PO and WDP module nodes
    for spec in specs24 {
        let nid = text(spec, "id")?;
        let (stage, module, oracle) = (text(spec, "stage")?, text(spec, "lean_module")?, text(spec, "python_oracle")?);
        let title_slug = text(spec, "title_slug")?;
        let num = nid.split('-').nth(1).unwrap_or("");
        let doc_rel = format!("dag/derivations/{stage}/tfq_{num}_{}.md", slugify(title_slug));
        let uuid = field(&read_paper(&doc_rel)?, "uuid", &doc_rel)?;
        let (chain, first_parent, layer, refs) = if stage == "03_finite_obstruction" {
            (&po_ext_ids, "DER-09", "3_FINITE_OBSTRUCTION_AND_GAUGE", ["N08", "RT-03"])
        } else {
            (&wdp_ext_ids, "TFQ-0678", "6_WDP_CANONICAL_CHAPTER", ["N14", "RT-07"])
        };
        let idx = chain.iter().position(|x| x == nid).ok_or_else(|| format!("{nid} is not in its stage chain"))?;
        let parent = if idx == 0 { first_parent.to_string() } else { chain[idx - 1].clone() };
        let children = chain.get(idx + 1).cloned().into_iter().collect();
        let (_, _, theorems) = receipts.of(module)?;
        let statement = hygiene.sanitize(&format!(
            "{} Constructively formalized in Lean 4.33.0 module {module} across {} checked declaration(s).",
            text(spec, "description")?,
            theorems.len()
        ))?;
        let extra_checks = if oracle == "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py" {
            vec![oracle.to_string()]
        } else {
            Vec::new()
        };
        nodes.push(chapter_node(
            Chapter {
                lean_only: false,
                id: nid,
                code: text(spec, "code")?,
                uuid: &uuid,
                parents: vec![parent.clone()],
                children,
                stage,
                claim_type: "DERIVED",
                layer,
                title: dash_title(title_slug),
                statement,
                refs,
                module,
                python_module: oracle,
                extra_checks,
                doc_rel,
            },
            &receipts,
        )?);
        edges.push(owe01_edge(nid));
        edges.push(edge(&parent, nid, "derives", format!("Canonical progression derives {nid} from {parent}.")));
    }

    // 6. DER-86 OccurrenceLadder node
    let (occ_rec, _, occ_theorems) = receipts.of("OccurrenceLadder")?;
    nodes.push(J::obj(vec![
        ("id", J::s("DER-86")),
        ("code", J::s("OCCURRENCE-LADDER-POSSIBLE-OCCURRED-WITNESSED-RETAINED")),
        ("bucket", J::s("DERIVED")),
        ("status_detail", J::s("LEAN4_AND_RUST_VERIFIED")),
        ("layer", J::s("1_MINIMAL_CHAIN_CORE")),
        (
            "title",
            J::s("Occurrence Ladder: Asserted, Irreflexive, Readout-Separated, Occurred, and Retained Witnessing"),
        ),
        ("statement", J::s(DER_86_STATEMENT)),
        ("research_map_refs", J::strs(&["N03", "N04", "N08", "N09", "N12", "RT-09"])),
        (
            "holds_on",
            J::strs(&["S0_lean_core_host", "S1_off_diagonal_pair_witness", "S4_retention_state_bit", "M3_step_history_dynamics"]),
        ),
        ("defines_terms", J::Arr(Vec::new())),
        (
            "artifacts",
            J::obj(vec![
                ("lean_file", J::s(receipts.binding("OccurrenceLadder").and_then(|b| b.g("source").as_str())
                    .unwrap_or("fm/lean/Studies/OccurrenceLadder.lean"))),
                ("lean_module", J::s("OccurrenceLadder")),
                ("receipt_json", J::Str(occ_rec)),
                ("lean_theorems", J::strs(&occ_theorems)),
                (
                    "rust_checks",
                    J::strs(&rust_checks_of(
                        src.root(),
                        &["scripts/check_primitive_difference.py".to_string(), "tests/test_occurrence_ladder_mutations.py".to_string()],
                    )?),
                ),
                ("doc_refs", J::strs(&["dag/derivations/01_pregenesis/foundation_notes/occurrence_ladder.md", "dag/derivations/01_pregenesis/foundation_notes/research_map.md"])),
            ]),
        ),
    ]));
    for (from, kind, note) in [
        ("OWE-01", "supplies_terms", "OccurrenceLadder requires Lean core host S0_lean_core_host."),
        ("OWE-02", "supplies_terms", "OccurrenceLadder requires off-diagonal pair witness S1_off_diagonal_pair_witness."),
        ("OWE-03", "supplies_terms", "OccurrenceLadder requires retention state bit S4_retention_state_bit."),
        ("OWE-04", "supplies_terms", "OccurrenceLadder requires step history dynamics M3_step_history_dynamics."),
        ("DER-01", "derives", "OccurrenceLadder imports PrimitiveDifference."),
        ("DER-02", "derives", "OccurrenceLadder imports TorsorAndOperations (IsApart)."),
        ("DER-05", "derives", "OccurrenceLadder extends RetentionAndRefusal log and reread semantics."),
    ] {
        edges.push(edge(from, "DER-86", kind, note.to_string()));
    }

    Ok((inventory, nodes, edges))
}

const IMG_03_SUFFIX: &str = " Remains IMAGINED: integer polarization uniqueness (DER-82) requires \
pricing reciprocity (OWE-14), capacity conservation (OWE-15), and a fixed \
real-embedded sqrt(2) scalar action (OWE-16) to cross the Z[sqrt(2)] Galois \
plurality boundary (DER-80).";
const IMG_04_SUFFIX: &str = " Remains IMAGINED: while DER-79 bounds capacity-respecting two-setting \
readouts by s^2 <= 8, full frame additivity across multi-outcome projectors \
still requires discharging frame_additivity_terms.";

fn node_id(n: &J) -> &str {
    n.g("id").as_str().unwrap_or("")
}

/// A statement/evidence review applies to the rebuilt node only if the reviewed
/// claim and its declared terms, status and referenced artifacts are unchanged.
/// This is a metadata comparison; underlying source/receipt bytes are checked
/// separately by DAG validation and still need a new review when semantics move.
fn same_reviewed_claim(previous: &J, rebuilt: &J) -> bool {
    [
        "code", "bucket", "status_detail", "layer", "title", "statement",
        "holds_on", "defines_terms", "evidence_class", "artifacts",
    ]
    .iter()
    .all(|field| previous.g(field) == rebuilt.g(field))
}

/// The old review remains in Git history. A changed claim is neither
/// MATCHED nor MISMATCH on the old review's authority: it is STALE, which the
/// tripartite classifier treats as a barrier to perfection until re-reviewed.
fn inherited_alignment(previous: &J, rebuilt: &J) -> J {
    if same_reviewed_claim(previous, rebuilt) {
        previous.g("claim_alignment").clone()
    } else {
        J::obj(vec![
            ("status", J::s(crate::claim_alignment::STALE)),
            ("note", J::s("Previous claim_alignment no longer covers the rebuilt statement, terms or evidence references; previous review remains in Git history.")),
        ])
    }
}

/// The rebuilt DAG data (nothing is written).
pub fn rebuild(data: &J, inputs: &J, src: &Source) -> Result<J, String> {
    let mut data = data.clone();
    let (mut inventory, ext_nodes, ext_edges) = wave2_and_po_extension(inputs, src)?;
    let mut new_nodes: Vec<J> = inputs.g("new_nodes").items().to_vec();
    new_nodes.extend(ext_nodes);
    let mut new_edges: Vec<J> = inputs.g("new_edges").items().to_vec();
    new_edges.extend(ext_edges);

    // The historical receipt table covers only part of the current DAG.
    let table_modules: HashSet<&str> = inputs.g("receipts").items().iter()
        .flat_map(|row| [row.items().first().and_then(J::as_str), row.items().get(2).and_then(|b| b.g("module").as_str())])
        .flatten().collect();
    inventory.extend(data.g("lean_inventory").items().iter().filter(|e| {
        e.g("module").as_str().is_some_and(|module| !table_modules.contains(module))
    }).cloned());
    data.set("lean_inventory", J::Arr(inventory));

    // 2. terms_catalog
    let mut catalog = data.g("terms_catalog").clone();
    for kv in inputs.g("new_terms_catalog").items() {
        if let (Some(k), Some(v)) = (kv.items().first().and_then(J::as_str), kv.items().get(1)) {
            catalog.set(k, v.clone());
        }
    }
    data.set("terms_catalog", catalog);

    // 3. nodes; rust_modules of a rebuilt node is carried over from the node it replaces
    let old_nodes = data.g("nodes").items().to_vec();
    let curated: HashSet<&str> = old_nodes.iter().map(node_id).filter(|id| matches!(*id, "TFQ-0536" | "TFQ-0537")).collect();
    new_nodes.retain(|node| !curated.contains(node_id(node)));
    new_edges.retain(|edge| !edge.g("to").as_str().is_some_and(|id| curated.contains(id)));
    let rust_modules: HashMap<String, J> = old_nodes
        .iter()
        .filter_map(|n| Some((node_id(n).to_string(), n.g("artifacts").get("rust_modules")?.clone())))
        .collect();
    let scoped_receipts: HashSet<&str> = inputs.g("receipts").items().iter()
        .filter(|row| row.items().get(2).is_some_and(|b| b.g("scoped_project") == &J::Bool(true)))
        .filter_map(|row| row.items().get(1).and_then(J::as_str)).collect();
    let prior_evidence: HashMap<&str, &J> = old_nodes.iter().map(|n| (node_id(n), n.g("artifacts"))).collect();
    for node in new_nodes.iter_mut() {
        if let Some(prior) = prior_evidence.get(node_id(node)) {
            if let Some(arts) = node.get_mut("artifacts") {
                let same_receipt = prior.g("receipt_json").as_str().is_some_and(|r|
                    scoped_receipts.contains(r) && arts.g("receipt_json").as_str() == Some(r));
                if same_receipt {
                    for field in ["lean_file", "lean_module", "lean_theorems", "supporting_lean_proofs"] {
                        if let Some(value) = prior.get(field) {
                            arts.set(field, value.clone());
                        }
                    }
                }
            }
        }
        if let Some(mods) = rust_modules.get(node_id(node)) {
            if node.get("artifacts").is_none() {
                node.set("artifacts", J::Obj(Vec::new()));
            }
            if let Some(artifacts) = node.get_mut("artifacts") {
                artifacts.set("rust_modules", mods.clone());
            }
        }
    }
    let new_ids: HashSet<String> = new_nodes.iter().map(|n| node_id(n).to_string()).collect();
    let mut nodes: Vec<J> =
        old_nodes.iter().filter(|n| {
            let id = node_id(n);
            curated.contains(id) || (!new_ids.contains(id) && !id.starts_with("TFQ-"))
        }).cloned().collect();
    for node in nodes.iter_mut() {
        let (marker, suffix) = match node_id(node) {
            "IMG-03" => ("OWE-14", IMG_03_SUFFIX),
            "IMG-04" => ("DER-79", IMG_04_SUFFIX),
            _ => continue,
        };
        let statement = node.g("statement").as_str().unwrap_or("").to_string();
        if !statement.contains(marker) {
            node.set("statement", J::Str(format!("{}{suffix}", statement.trim_end())));
        }
    }
    nodes.extend(new_nodes);

    // Derivation paths for the original generator range follow its naming convention.
    for node in nodes.iter_mut() {
        let nid = node_id(node).to_string();
        let Some(num) = nid.strip_prefix("DER-").and_then(|n| n.parse::<i64>().ok()) else { continue };
        if num > 86 {
            continue;
        }
        let stage_dir = if num <= 30 || num == 86 { "01_pregenesis" } else { "06_wdp" };
        let der_doc = format!(
            "dag/derivations/{stage_dir}/der_{num:02}_{}.md",
            slugify(node.g("code").as_str().unwrap_or(""))
        );
        if node.get("artifacts").is_none() {
            node.set("artifacts", J::Obj(Vec::new()));
        }
        let artifacts = node.get_mut("artifacts").unwrap();
        if artifacts.get("doc_refs").is_none() {
            artifacts.set("doc_refs", J::Arr(Vec::new()));
        }
        if let Some(refs) = artifacts.get_mut("doc_refs").and_then(J::as_arr_mut) {
            if !refs.iter().any(|r| r.as_str() == Some(der_doc.as_str())) {
                refs.push(J::Str(der_doc));
            }
        }
    }

    // An old review is not an authorization for a newly generated claim.
    // Restore it only if every material comparison field is unchanged, after
    // both the rust-module and derivation-doc references have been finalized.
    let reviewed: HashMap<String, &J> = old_nodes
        .iter()
        .filter(|n| n.get("claim_alignment").is_some())
        .map(|n| (node_id(n).to_string(), n))
        .collect();
    for node in nodes.iter_mut() {
        if node.get("claim_alignment").is_some() {
            continue; // an explicit new record is not an inherited review
        }
        if let Some(previous) = reviewed.get(node_id(node)) {
            node.set("claim_alignment", inherited_alignment(previous, node));
        }
    }

    // 4. edges
    let valid: HashSet<String> = nodes.iter().map(|n| node_id(n).to_string()).collect();
    let key = |e: &J| (e.g("from").as_str().unwrap_or("").to_string(), e.g("to").as_str().unwrap_or("").to_string());
    let new_keys: HashSet<(String, String)> = new_edges.iter().map(key).collect();
    let mut edges: Vec<J> = data
        .g("edges")
        .items()
        .iter()
        .filter(|e| {
            let k = key(e);
            !new_keys.contains(&k) && valid.contains(&k.0) && valid.contains(&k.1)
        })
        .cloned()
        .collect();
    edges.extend(new_edges);

    // 5. bucket counts
    let mut buckets = data.g("buckets").clone();
    for bucket in ["DERIVED", "OWED", "IMAGINED"] {
        let count = nodes.iter().filter(|n| n.g("bucket").as_str() == Some(bucket)).count();
        if let Some(b) = buckets.get_mut(bucket) {
            b.set("count", J::int(count as i64));
        }
    }
    data.set("buckets", buckets);
    data.set("nodes", J::Arr(nodes));
    data.set("edges", J::Arr(edges));
    Ok(data)
}

/// Ids of the nodes present before and after whose content a rebuild changes, and the ids it
/// removes or adds.
pub struct RebuildReport {
    pub changed: Vec<String>,
    pub removed: Vec<String>,
    pub added: Vec<String>,
    pub inventory_changed: bool,
    pub edges_changed: bool,
}

pub fn rebuild_report(before: &J, after: &J) -> RebuildReport {
    let index = |d: &J| -> HashMap<String, J> {
        d.g("nodes").items().iter().map(|n| (node_id(n).to_string(), n.clone())).collect()
    };
    let (b, a) = (index(before), index(after));
    let order = |d: &J| -> Vec<String> { d.g("nodes").items().iter().map(|n| node_id(n).to_string()).collect() };
    RebuildReport {
        changed: order(before).into_iter().filter(|id| a.get(id).is_some_and(|n| n != &b[id])).collect(),
        removed: order(before).into_iter().filter(|id| !a.contains_key(id)).collect(),
        added: order(after).into_iter().filter(|id| !b.contains_key(id)).collect(),
        inventory_changed: before.g("lean_inventory") != after.g("lean_inventory"),
        edges_changed: before.g("edges") != after.g("edges"),
    }
}

/// The text the builder writes for `data`: `json.dumps(data, indent=2)` and a final newline.
pub fn dag_text(data: &J) -> String {
    format!("{}\n", data.dumps_indent2(true))
}

/// The summary the builder prints after writing.
pub fn summary(data: &J) -> J {
    J::obj(vec![
        ("updated", J::Bool(true)),
        ("total_nodes", J::int(data.g("nodes").items().len() as i64)),
        (
            "buckets",
            J::Obj(data.g("buckets").members().iter().map(|(k, v)| (k.clone(), v.g("count").clone())).collect()),
        ),
        ("lean_inventory_count", J::int(data.g("lean_inventory").items().len() as i64)),
        ("total_edges", J::int(data.g("edges").items().len() as i64)),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rebuilt_claim_review_does_not_follow_changed_statement_or_receipt() {
        let old = J::parse(r#"{"id":"DER-1","code":"x","bucket":"DERIVED","status_detail":"LEAN4_AND_RUST_VERIFIED","statement":"A","holds_on":["S0"],"artifacts":{"receipt_json":"r1"},"claim_alignment":{"status":"MATCHED","reviewed":"2026-11-17","note":"Compared A with r1"}}"#).unwrap();
        let mut new = old.clone();
        new.remove("claim_alignment");
        assert!(same_reviewed_claim(&old, &new));
        assert_eq!(inherited_alignment(&old, &new).g("status").as_str(), Some("MATCHED"));
        new.set("statement", J::s("B"));
        assert_eq!(inherited_alignment(&old, &new).g("status").as_str(), Some("STALE"));
        assert!(!same_reviewed_claim(&old, &new));
        new.set("statement", J::s("A"));
        assert!(same_reviewed_claim(&old, &new));
        new.set("artifacts", J::obj(vec![("receipt_json", J::s("r2"))]));
        assert!(!same_reviewed_claim(&old, &new));
        new.set("artifacts", old.g("artifacts").clone());
        new.set("holds_on", J::strs(&["S0", "S1"]));
        assert!(!same_reviewed_claim(&old, &new));
    }

    #[test]
    fn registered_wave1_checker_uses_the_flattened_directory() {
        let root = codex_check_common::repo_root();
        let actual = map_check(&root, "scripts/check_primitive_difference.py").unwrap();
        assert_eq!(actual.as_deref(), Some("code/rust/checks/checks_g02/bin/check_primitive_difference.rs"));
    }

    #[test]
    fn slugs_and_titles() {
        assert_eq!(slugify("WDP-COUNTING-COST--Forced!"), "wdp_counting_cost_forced");
        assert_eq!(slugify(&"a-".repeat(40)).len(), 63);
        assert_eq!(capitalize("mIXED case"), "Mixed case");
        assert_eq!(title_case("finite obstruction-gauge 2d"), "Finite Obstruction-Gauge 2D");
        assert_eq!(dash_title("pointed-relation-APARTNESS"), "Pointed Relation Apartness");
    }

    #[test]
    fn paper_fields() {
        let paper = "---\nuuid:   \"abc-1\"\ncode: \"X-Y\"\nempty: \"\"\n---\n# TFQ-0601:  A Title \r\n";
        assert_eq!(quoted_field(paper, "uuid").as_deref(), Some("abc-1"));
        assert_eq!(quoted_field(paper, "code").as_deref(), Some("X-Y"));
        assert_eq!(quoted_field(paper, "empty"), None);
        assert_eq!(tfq_heading(paper).as_deref(), Some("A Title"));
        assert_eq!(tfq_heading("#TFQ-1: no space"), None);
    }

    #[test]
    fn hygiene_replaces_and_keeps_case() {
        let inputs = J::obj(vec![
            ("hygiene_forbidden_phrases", J::strs(&["proves", "prove", "clearly"])),
            ("hygiene_replacements", J::Arr(vec![J::strs(&["proves", "establishes"])])),
            ("hygiene_default_replacement", J::s("established")),
        ]);
        let h = Hygiene::from_inputs(&inputs);
        assert_eq!(h.sanitize("It proves X. Clearly improves.").unwrap(), "It establishes X. Established improves.");
    }
}

/// The Rust checks that replaced the Python checks named in the input tables, in order and
/// without duplicates; an entry with no Rust replacement is an error.
fn rust_checks_of(root: &std::path::Path, legacy: &[String]) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    for py in legacy {
        let rs = map_check(root, py)?.ok_or_else(|| format!("{py}: no Rust check replaces it"))?;
        if !out.contains(&rs) {
            out.push(rs);
        }
    }
    Ok(out)
}
