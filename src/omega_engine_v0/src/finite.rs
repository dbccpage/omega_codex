//! Finite categories and their unit, associativity, and closure laws.
//!
//! Borrowed from the historical catkit copies. This is a table of named
//! arrows, not a proof of the Yoneda lemma.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: String,
    pub src: Obj,
    pub tgt: Obj,
}

#[derive(Debug, Default, Clone)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    /// `(f, g)` stores the composite `g` after `f`.
    pub compose: BTreeMap<(String, String), String>,
    pub id_of: BTreeMap<String, String>,
}

impl FiniteCategory {
    pub fn add_object(&mut self, name: &str) {
        self.objects.insert(Obj(name.to_string()));
        let id = format!("id_{name}");
        self.morphisms.insert(Mor {
            name: id.clone(),
            src: Obj(name.to_string()),
            tgt: Obj(name.to_string()),
        });
        self.id_of.insert(name.to_string(), id);
    }

    pub fn add_morphism(&mut self, name: &str, src: &str, tgt: &str) {
        self.morphisms.insert(Mor {
            name: name.to_string(),
            src: Obj(src.to_string()),
            tgt: Obj(tgt.to_string()),
        });
    }

    pub fn set_composition(&mut self, f: &str, g: &str, gof: &str) {
        self.compose
            .insert((f.to_string(), g.to_string()), gof.to_string());
    }

    pub fn hom<'a>(&'a self, a: &Obj, b: &Obj) -> Vec<&'a Mor> {
        self.morphisms
            .iter()
            .filter(|m| &m.src == a && &m.tgt == b)
            .collect()
    }

    pub fn morphism(&self, name: &str) -> Option<&Mor> {
        self.morphisms.iter().find(|m| m.name == name)
    }

    pub fn compose2<'a>(&'a self, f: &Mor, g: &Mor) -> Option<&'a Mor> {
        if f.tgt != g.src {
            return None;
        }
        let name = self.compose.get(&(f.name.clone(), g.name.clone()))?;
        self.morphism(name)
    }

    pub fn arrow2() -> Self {
        let mut c = FiniteCategory::default();
        c.add_object("a");
        c.add_object("b");
        c.add_morphism("f", "a", "b");
        let id_a = c.id_of["a"].clone();
        let id_b = c.id_of["b"].clone();
        c.set_composition(&id_a, "f", "f");
        c.set_composition("f", &id_b, "f");
        c.set_composition(&id_a, &id_a, &id_a);
        c.set_composition(&id_b, &id_b, &id_b);
        c
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawViolation {
    pub law: &'static str,
    pub detail: String,
}

pub fn check_identity_law(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    for m in &cat.morphisms {
        let Some(id_src_name) = cat.id_of.get(&m.src.0) else {
            violations.push(LawViolation {
                law: "identity_existence",
                detail: format!("no identity for object {}", m.src.0),
            });
            continue;
        };
        let Some(id_tgt_name) = cat.id_of.get(&m.tgt.0) else {
            violations.push(LawViolation {
                law: "identity_existence",
                detail: format!("no identity for object {}", m.tgt.0),
            });
            continue;
        };
        let Some(id_src) = cat.morphism(id_src_name) else {
            violations.push(LawViolation {
                law: "identity_existence",
                detail: format!("identity {id_src_name} is not a morphism"),
            });
            continue;
        };
        let Some(id_tgt) = cat.morphism(id_tgt_name) else {
            violations.push(LawViolation {
                law: "identity_existence",
                detail: format!("identity {id_tgt_name} is not a morphism"),
            });
            continue;
        };

        match cat.compose2(id_src, m) {
            Some(result) if result.name == m.name => {}
            Some(result) => violations.push(LawViolation {
                law: "left_identity",
                detail: format!(
                    "id_{} then {} = {} instead of {}",
                    m.src.0, m.name, result.name, m.name
                ),
            }),
            None => violations.push(LawViolation {
                law: "left_identity",
                detail: format!("id_{} then {} has no composite", m.src.0, m.name),
            }),
        }
        match cat.compose2(m, id_tgt) {
            Some(result) if result.name == m.name => {}
            Some(result) => violations.push(LawViolation {
                law: "right_identity",
                detail: format!(
                    "{} then id_{} = {} instead of {}",
                    m.name, m.tgt.0, result.name, m.name
                ),
            }),
            None => violations.push(LawViolation {
                law: "right_identity",
                detail: format!("{} then id_{} has no composite", m.name, m.tgt.0),
            }),
        }
    }
    violations
}

pub fn check_associativity(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    let mors: Vec<&Mor> = cat.morphisms.iter().collect();
    for &f in &mors {
        for &g in &mors {
            if f.tgt != g.src {
                continue;
            }
            for &h in &mors {
                if g.tgt != h.src {
                    continue;
                }
                let left = cat.compose2(f, g).and_then(|fg| cat.compose2(fg, h));
                let right = cat.compose2(g, h).and_then(|gh| cat.compose2(f, gh));
                match (left, right) {
                    (Some(l), Some(r)) if l.name == r.name => {}
                    (Some(l), Some(r)) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!(
                            "({};{});{} = {} and {};({};{}) = {}",
                            f.name, g.name, h.name, l.name, f.name, g.name, h.name, r.name
                        ),
                    }),
                    (None, _) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!("({};{});{} undefined", f.name, g.name, h.name),
                    }),
                    (_, None) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!("{};({};{}) undefined", f.name, g.name, h.name),
                    }),
                }
            }
        }
    }
    violations
}

pub fn check_composition_closure(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if f.tgt != g.src {
                continue;
            }
            if cat.compose2(f, g).is_none() {
                violations.push(LawViolation {
                    law: "composition_closure",
                    detail: format!("{} then {} has no composite", f.name, g.name),
                });
            }
        }
    }
    violations
}

pub fn validate_category(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = check_identity_law(cat);
    violations.extend(check_associativity(cat));
    violations.extend(check_composition_closure(cat));
    violations
}

pub fn triangle() -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for name in ["a", "b", "c"] {
        cat.add_object(name);
    }
    cat.add_morphism("f", "a", "b");
    cat.add_morphism("g", "b", "c");
    cat.add_morphism("gf", "a", "c");
    let id_a = cat.id_of["a"].clone();
    let id_b = cat.id_of["b"].clone();
    let id_c = cat.id_of["c"].clone();
    for id in [&id_a, &id_b, &id_c] {
        cat.set_composition(id, id, id);
    }
    cat.set_composition(&id_a, "f", "f");
    cat.set_composition("f", &id_b, "f");
    cat.set_composition(&id_b, "g", "g");
    cat.set_composition("g", &id_c, "g");
    cat.set_composition(&id_a, "gf", "gf");
    cat.set_composition("gf", &id_c, "gf");
    cat.set_composition("f", "g", "gf");
    cat
}

pub fn discrete(n: usize) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for i in 0..n {
        let name = format!("o{i}");
        cat.add_object(&name);
        let id = cat.id_of[&name].clone();
        cat.set_composition(&id, &id, &id);
    }
    cat
}

/// Objects `o0` … `o(n-1)`. Reachability is the transitive closure of `edges`.
/// A hom-set has at most one non-identity arrow.
pub fn poset_category(n: usize, edges: &[(usize, usize)]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for i in 0..n {
        cat.add_object(&format!("o{i}"));
    }
    let mut reach = vec![vec![false; n]; n];
    for i in 0..n {
        reach[i][i] = true;
    }
    for &(i, j) in edges {
        if i < n && j < n && i != j {
            reach[i][j] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }
    for i in 0..n {
        for j in 0..n {
            if i != j && reach[i][j] {
                cat.add_morphism(&format!("m_{i}_{j}"), &format!("o{i}"), &format!("o{j}"));
            }
        }
    }
    let all_mors: Vec<Mor> = cat.morphisms.iter().cloned().collect();
    for m1 in &all_mors {
        for m2 in &all_mors {
            if m1.tgt != m2.src {
                continue;
            }
            let result_name = if m1.src == m2.tgt {
                cat.id_of[&m1.src.0].clone()
            } else if m1.src == m1.tgt {
                m2.name.clone()
            } else if m2.src == m2.tgt {
                m1.name.clone()
            } else {
                let i: usize = m1.src.0[1..].parse().expect("poset object index");
                let k: usize = m2.tgt.0[1..].parse().expect("poset object index");
                format!("m_{i}_{k}")
            };
            cat.set_composition(&m1.name, &m2.name, &result_name);
        }
    }
    cat
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arrow_triangle_discrete_and_poset_obey_the_laws() {
        assert!(validate_category(&FiniteCategory::arrow2()).is_empty());
        assert!(validate_category(&triangle()).is_empty());
        for n in 0..6 {
            assert!(validate_category(&discrete(n)).is_empty());
        }
        let linear = poset_category(4, &[(0, 1), (1, 2), (2, 3)]);
        assert!(validate_category(&linear).is_empty());
        assert!(linear.morphism("m_0_3").is_some());
        assert!(validate_category(&poset_category(4, &[(0, 1), (0, 2), (1, 3), (2, 3)])).is_empty());
        assert!(validate_category(&poset_category(1, &[])).is_empty());
    }

    #[test]
    fn a_missing_identity_and_a_missing_composite_are_violations() {
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.id_of.remove("A");
        let violations = check_identity_law(&cat);
        assert!(violations.iter().any(|v| v.law == "identity_existence"));

        let mut open = FiniteCategory::default();
        open.add_object("A");
        open.add_object("B");
        open.add_object("C");
        open.add_morphism("f", "A", "B");
        open.add_morphism("g", "B", "C");
        let violations = check_composition_closure(&open);
        assert!(violations.iter().any(|v| v.law == "composition_closure"));
    }
}
