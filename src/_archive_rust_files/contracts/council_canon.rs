//! Council canon: checked relational projection (keys, functional dependencies, BCNF).
//!
//! AuthorityEffect: None. Nothing here admits a council; it refuses a canon whose
//! declared keys, functional dependencies or foreign keys do not hold.
//!
//! The functional-dependency mathematics is the finite kernel in
//! `engine_category_theory::finite_functional_dependencies`, the same kernel the
//! surviving BCNF compiler (`auto_p::compiler::sql_normal_form`) calls. This
//! module does not call `auto_p` itself; it shares the kernel. The old cycle
//! `auto_p -> omega_wdp -> engine_policy -> engine_contracts` is gone now that
//! `auto_p` no longer depends on `omega_wdp`.
//!
//! The file is also compiled into `build.rs` through `#[path]`, so it uses no `crate::` paths.

use engine_category_theory::finite_functional_dependencies::{FdSchema, FunctionalDependency};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Spec {
    pub schema_version: String,
    pub authority_effect: String,
    pub canon: String,
    pub canon_schema_version: String,
    pub fd_budget: u64,
    pub relations: Vec<RelationSpec>,
    pub foreign_keys: Vec<ForeignKeySpec>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RelationSpec {
    pub name: String,
    pub from: Vec<String>,
    /// Relation attribute -> canon field.
    pub columns: BTreeMap<String, String>,
    pub keys: Vec<Vec<String>>,
    pub fds: Vec<FdSpec>,
    #[serde(default)]
    pub excluded_attributes: BTreeMap<String, String>,
    #[serde(default)]
    pub note: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FdSpec {
    pub determinant: Vec<String>,
    pub dependent: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForeignKeySpec {
    pub from: String,
    pub columns: Vec<String>,
    pub to: String,
    pub to_columns: Vec<String>,
    #[serde(default)]
    pub nullable: bool,
}

/// A named reason the canon is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonRefusal {
    SpecInvalid(String),
    CanonInvalid(String),
    MissingField {
        relation: String,
        row: usize,
        field: String,
    },
    DuplicateKey {
        relation: String,
        key: String,
        value: String,
    },
    FdViolatedByInstance {
        relation: String,
        fd: String,
        determinant_value: String,
    },
    KeyNotImpliedByFds {
        relation: String,
        key: String,
    },
    BcnfViolation {
        relation: String,
        fd: String,
    },
    DanglingForeignKey {
        relation: String,
        columns: String,
        value: String,
        target: String,
    },
    Unsupported {
        relation: String,
        detail: String,
    },
}

impl std::fmt::Display for CanonRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SpecInvalid(d) => write!(f, "SPEC_INVALID: {d}"),
            Self::CanonInvalid(d) => write!(f, "CANON_INVALID: {d}"),
            Self::MissingField { relation, row, field } => {
                write!(f, "MISSING_FIELD: {relation} row {row} has no field {field}")
            }
            Self::DuplicateKey { relation, key, value } => {
                write!(f, "DUPLICATE_KEY: {relation}.{key} = {value}")
            }
            Self::FdViolatedByInstance { relation, fd, determinant_value } => write!(
                f,
                "FD_VIOLATED_BY_INSTANCE: {relation}: {fd} fails at determinant value {determinant_value}"
            ),
            Self::KeyNotImpliedByFds { relation, key } => {
                write!(f, "KEY_NOT_IMPLIED_BY_FDS: {relation}: declared key {key} does not determine every attribute")
            }
            Self::BcnfViolation { relation, fd } => {
                write!(f, "BCNF_VIOLATION: {relation}: {fd} has a determinant that is not a superkey")
            }
            Self::DanglingForeignKey { relation, columns, value, target } => write!(
                f,
                "DANGLING_FOREIGN_KEY: {relation}({columns}) = {value} has no row in {target}"
            ),
            Self::Unsupported { relation, detail } => write!(f, "UNSUPPORTED: {relation}: {detail}"),
        }
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CanonReport {
    /// (relation, row count)
    pub relations: Vec<(String, usize)>,
    pub fds_checked: usize,
    pub foreign_keys_checked: usize,
}

type Table = Vec<Vec<String>>;

fn scalar_text(v: &serde_yaml::Value) -> Option<String> {
    match v {
        serde_yaml::Value::Null => Some("null".to_string()),
        serde_yaml::Value::Bool(b) => Some(b.to_string()),
        serde_yaml::Value::Number(n) => Some(n.to_string()),
        serde_yaml::Value::String(s) => Some(s.clone()),
        _ => None,
    }
}

fn mask(attrs: &[String], index: &BTreeMap<&str, usize>) -> Option<u16> {
    let mut m = 0u16;
    for a in attrs {
        m |= 1u16 << *index.get(a.as_str())?;
    }
    Some(m)
}

fn render_fd(det: &[String], dep: &[String]) -> String {
    format!("{} -> {}", det.join(","), dep.join(","))
}

fn load_table(
    rel: &RelationSpec,
    canon: &serde_yaml::Value,
    cols: &[(&String, &String)],
    nullable: &BTreeSet<(String, String)>,
    out: &mut Vec<CanonRefusal>,
) -> Table {
    let mut node = canon;
    for step in &rel.from {
        match node.get(step.as_str()) {
            Some(n) => node = n,
            None => {
                out.push(CanonRefusal::CanonInvalid(format!(
                    "{}: path {} missing at {step}",
                    rel.name,
                    rel.from.join(".")
                )));
                return Vec::new();
            }
        }
    }
    let Some(seq) = node.as_sequence() else {
        out.push(CanonRefusal::CanonInvalid(format!(
            "{}: {} is not a sequence",
            rel.name,
            rel.from.join(".")
        )));
        return Vec::new();
    };
    let mut table = Vec::new();
    for (i, row) in seq.iter().enumerate() {
        let mut cells = Vec::new();
        for (attr, field) in cols {
            // An absent `parent`-style field is read as null only when the spec names it nullable
            // through the foreign key; otherwise absence is a refusal.
            match row.get(field.as_str()) {
                Some(v) => match scalar_text(v) {
                    Some(t) => cells.push(t),
                    None => {
                        out.push(CanonRefusal::Unsupported {
                            relation: rel.name.clone(),
                            detail: format!(
                                "row {i} field {field} (attribute {attr}) is not a scalar"
                            ),
                        });
                        cells.push(String::new());
                    }
                },
                None if nullable.contains(&(rel.name.clone(), (*attr).clone())) => {
                    cells.push("null".to_string())
                }
                None => {
                    out.push(CanonRefusal::MissingField {
                        relation: rel.name.clone(),
                        row: i,
                        field: (*field).clone(),
                    });
                    cells.push(String::new());
                }
            }
        }
        table.push(cells);
    }
    table
}

/// Check the canon against the declared projection. Returns every refusal found.
pub fn check(spec_yaml: &str, canon_yaml: &str) -> Result<CanonReport, Vec<CanonRefusal>> {
    let spec: Spec = serde_yaml::from_str(spec_yaml)
        .map_err(|e| vec![CanonRefusal::SpecInvalid(e.to_string())])?;
    let canon: serde_yaml::Value = serde_yaml::from_str(canon_yaml)
        .map_err(|e| vec![CanonRefusal::CanonInvalid(e.to_string())])?;
    check_parsed(&spec, &canon)
}

pub fn check_parsed(
    spec: &Spec,
    canon: &serde_yaml::Value,
) -> Result<CanonReport, Vec<CanonRefusal>> {
    let mut out: Vec<CanonRefusal> = Vec::new();
    let mut report = CanonReport::default();

    if spec.schema_version != "omega.council_relations.v1" || spec.authority_effect != "None" {
        out.push(CanonRefusal::SpecInvalid(
            "schema_version or authority_effect not as declared".into(),
        ));
    }
    let canon_version = canon
        .get("schema_version")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if canon_version != spec.canon_schema_version {
        out.push(CanonRefusal::CanonInvalid(format!(
            "canon schema_version {canon_version:?} != declared {:?}",
            spec.canon_schema_version
        )));
    }
    let nullable: BTreeSet<(String, String)> = spec
        .foreign_keys
        .iter()
        .filter(|f| f.nullable)
        .flat_map(|f| f.columns.iter().map(|c| (f.from.clone(), c.clone())))
        .collect();

    let mut tables: BTreeMap<&str, (Vec<&String>, Table)> = BTreeMap::new();
    for rel in &spec.relations {
        let attrs: Vec<&String> = rel.columns.keys().collect();
        if attrs.is_empty() || attrs.len() > 8 {
            out.push(CanonRefusal::Unsupported {
                relation: rel.name.clone(),
                detail: format!("{} attributes; the FD kernel supports 1..=8", attrs.len()),
            });
            continue;
        }
        let cols: Vec<(&String, &String)> = rel.columns.iter().collect();
        let table = load_table(rel, canon, &cols, &nullable, &mut out);
        let index: BTreeMap<&str, usize> = attrs
            .iter()
            .enumerate()
            .map(|(i, a)| (a.as_str(), i))
            .collect();

        // Duplicate-key check, one per declared key.
        for key in &rel.keys {
            let Some(idxs) = key
                .iter()
                .map(|a| index.get(a.as_str()).copied())
                .collect::<Option<Vec<_>>>()
            else {
                out.push(CanonRefusal::SpecInvalid(format!(
                    "{}: key {} names an unknown attribute",
                    rel.name,
                    key.join(",")
                )));
                continue;
            };
            let mut seen: BTreeSet<Vec<&str>> = BTreeSet::new();
            let mut reported: BTreeSet<Vec<&str>> = BTreeSet::new();
            for row in &table {
                let v: Vec<&str> = idxs.iter().map(|&i| row[i].as_str()).collect();
                if !seen.insert(v.clone()) && reported.insert(v.clone()) {
                    out.push(CanonRefusal::DuplicateKey {
                        relation: rel.name.clone(),
                        key: key.join(","),
                        value: v.join(","),
                    });
                }
            }
        }

        // Functional dependencies: kernel schema, instance check, key implication, BCNF.
        let mut deps = Vec::new();
        let mut rendered = Vec::new();
        let mut spec_ok = true;
        for fd in &rel.fds {
            match (mask(&fd.determinant, &index), mask(&fd.dependent, &index)) {
                (Some(determinant), Some(dependent)) => {
                    deps.push(FunctionalDependency {
                        determinant,
                        dependent,
                    });
                    rendered.push(render_fd(&fd.determinant, &fd.dependent));
                }
                _ => {
                    spec_ok = false;
                    out.push(CanonRefusal::SpecInvalid(format!(
                        "{}: FD {} names an unknown attribute",
                        rel.name,
                        render_fd(&fd.determinant, &fd.dependent)
                    )));
                }
            }
        }
        if spec_ok {
            let schema = FdSchema {
                arity: attrs.len(),
                dependencies: deps.clone(),
            };
            match schema.heading() {
                Err(e) => out.push(CanonRefusal::Unsupported {
                    relation: rel.name.clone(),
                    detail: format!("{e}"),
                }),
                Ok(heading) => {
                    for (fd, text) in deps.iter().zip(&rendered) {
                        report.fds_checked += 1;
                        let det: Vec<usize> = (0..attrs.len())
                            .filter(|i| fd.determinant >> i & 1 == 1)
                            .collect();
                        let dep: Vec<usize> = (0..attrs.len())
                            .filter(|i| fd.dependent >> i & 1 == 1)
                            .collect();
                        let mut seen: BTreeMap<Vec<&str>, Vec<&str>> = BTreeMap::new();
                        let mut reported: BTreeSet<Vec<&str>> = BTreeSet::new();
                        for row in &table {
                            let d: Vec<&str> = det.iter().map(|&i| row[i].as_str()).collect();
                            let r: Vec<&str> = dep.iter().map(|&i| row[i].as_str()).collect();
                            match seen.get(&d) {
                                Some(prev) if *prev != r => {
                                    if reported.insert(d.clone()) {
                                        out.push(CanonRefusal::FdViolatedByInstance {
                                            relation: rel.name.clone(),
                                            fd: text.clone(),
                                            determinant_value: d.join(","),
                                        });
                                    }
                                }
                                Some(_) => {}
                                None => {
                                    seen.insert(d, r);
                                }
                            }
                        }
                        if fd.dependent & !fd.determinant == 0 {
                            continue; // trivial FD
                        }
                        match schema.closure(fd.determinant, spec.fd_budget) {
                            Ok(w) if w.result == heading => {}
                            Ok(_) => out.push(CanonRefusal::BcnfViolation {
                                relation: rel.name.clone(),
                                fd: text.clone(),
                            }),
                            Err(e) => out.push(CanonRefusal::Unsupported {
                                relation: rel.name.clone(),
                                detail: format!("closure of {text}: {e}"),
                            }),
                        }
                    }
                    for key in &rel.keys {
                        if let Some(m) = mask(key, &index) {
                            match schema.closure(m, spec.fd_budget) {
                                Ok(w) if w.result == heading => {}
                                _ => out.push(CanonRefusal::KeyNotImpliedByFds {
                                    relation: rel.name.clone(),
                                    key: key.join(","),
                                }),
                            }
                        }
                    }
                }
            }
        }
        report.relations.push((rel.name.clone(), table.len()));
        tables.insert(rel.name.as_str(), (attrs, table));
    }

    for fk in &spec.foreign_keys {
        report.foreign_keys_checked += 1;
        let (Some((fa, ft)), Some((ta, tt))) =
            (tables.get(fk.from.as_str()), tables.get(fk.to.as_str()))
        else {
            out.push(CanonRefusal::SpecInvalid(format!(
                "foreign key {} -> {} names an unknown relation",
                fk.from, fk.to
            )));
            continue;
        };
        let pos = |attrs: &Vec<&String>, cols: &[String]| -> Option<Vec<usize>> {
            cols.iter()
                .map(|c| attrs.iter().position(|a| *a == c))
                .collect()
        };
        let (Some(fi), Some(ti)) = (pos(fa, &fk.columns), pos(ta, &fk.to_columns)) else {
            out.push(CanonRefusal::SpecInvalid(format!(
                "foreign key {} -> {} names an unknown attribute",
                fk.from, fk.to
            )));
            continue;
        };
        let targets: BTreeSet<Vec<&str>> = tt
            .iter()
            .map(|r| ti.iter().map(|&i| r[i].as_str()).collect())
            .collect();
        let mut reported: BTreeSet<Vec<&str>> = BTreeSet::new();
        for row in ft {
            let v: Vec<&str> = fi.iter().map(|&i| row[i].as_str()).collect();
            if fk.nullable && v.iter().all(|c| *c == "null") {
                continue;
            }
            if !targets.contains(&v) && reported.insert(v.clone()) {
                out.push(CanonRefusal::DanglingForeignKey {
                    relation: fk.from.clone(),
                    columns: fk.columns.join(","),
                    value: v.join(","),
                    target: format!("{}({})", fk.to, fk.to_columns.join(",")),
                });
            }
        }
    }

    if out.is_empty() {
        Ok(report)
    } else {
        Err(out)
    }
}
