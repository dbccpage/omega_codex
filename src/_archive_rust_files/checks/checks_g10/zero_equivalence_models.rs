//! Finite difference tables for the zero-equivalence bridge.
//!
//! A table is a square matrix of integer "difference values" and a set of
//! values read as zero. [`classify`] requires the zero-status relation to be
//! an equivalence, counts its classes, says whether the exact table and the
//! zero-status table are constant on pairs of classes, and checks, for every
//! equivalence relation on the carrier, that zero-status descends to it
//! exactly when it is contained in zero-status. Everything is exhaustive over
//! the given finite carrier; nothing is claimed beyond the tables checked.

use crate::pyjson::J;
use std::collections::BTreeSet;

pub type Table = Vec<Vec<i64>>;
type Relation = Vec<Vec<bool>>;

/// A declared case: table, zero set, expected class count, expected exact descent.
pub struct Fixture {
    pub name: &'static str,
    pub table: Table,
    pub zeros: BTreeSet<i64>,
    pub classes: usize,
    pub exact_descends: bool,
}

fn table(rows: &[&[i64]]) -> Table {
    rows.iter().map(|r| r.to_vec()).collect()
}

/// The four declared cases, in their declared order.
pub fn fixtures() -> Vec<Fixture> {
    vec![
        Fixture {
            name: "constantAllZero",
            table: table(&[&[0, 0], &[0, 0]]),
            zeros: BTreeSet::from([0, 1]),
            classes: 1,
            exact_descends: true,
        },
        Fixture {
            name: "nonconstantAllZero",
            table: table(&[&[0, 0], &[1, 1]]),
            zeros: BTreeSet::from([0, 1]),
            classes: 1,
            exact_descends: false,
        },
        Fixture {
            name: "binary",
            table: table(&[&[0, 1], &[1, 0]]),
            zeros: BTreeSet::from([0]),
            classes: 2,
            exact_descends: true,
        },
        Fixture {
            name: "rich",
            table: table(&[&[0, 0, 2], &[1, 1, 2], &[2, 2, 0]]),
            zeros: BTreeSet::from([0, 1]),
            classes: 2,
            exact_descends: false,
        },
    ]
}

/// Reflexive, symmetric and transitive.
pub fn is_equivalence(relation: &[Vec<bool>]) -> bool {
    let n = relation.len();
    (0..n).all(|x| relation[x][x])
        && (0..n).all(|x| (0..n).all(|y| relation[x][y] == relation[y][x]))
        && (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| !(relation[x][y] && relation[y][z]) || relation[x][z])))
}

/// All equivalence relations on `0..n`, by filtering all `2^(n*n)` relations.
pub fn equivalences(n: usize) -> Vec<Relation> {
    let cells = n * n;
    assert!(cells < 32, "carrier too large to enumerate");
    let mut out = Vec::new();
    for mask in 0u64..(1u64 << cells) {
        // Cell (x, y) is the (x*n + y)-th factor of the product, first factor slowest.
        let relation: Relation = (0..n)
            .map(|x| (0..n).map(|y| (mask >> (cells - 1 - (x * n + y))) & 1 == 1).collect())
            .collect();
        if is_equivalence(&relation) {
            out.push(relation);
        }
    }
    out
}

/// `values[x][y] == values[a][b]` whenever `x ~ a` and `y ~ b`.
pub fn descends<T: PartialEq>(values: &[Vec<T>], relation: &[Vec<bool>]) -> bool {
    let n = values.len();
    for x in 0..n {
        for a in 0..n {
            if !relation[x][a] {
                continue;
            }
            for y in 0..n {
                for b in 0..n {
                    if relation[y][b] && values[x][y] != values[a][b] {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Classification {
    pub classes: usize,
    pub exact_descends: bool,
    pub zero_status_descends: bool,
    pub candidate_equivalences: usize,
}

impl Classification {
    pub fn to_json(&self) -> J {
        J::obj(vec![
            ("classes", J::Int(self.classes as i64)),
            ("exact_descends", J::Bool(self.exact_descends)),
            ("zero_status_descends", J::Bool(self.zero_status_descends)),
            ("candidate_equivalences", J::Int(self.candidate_equivalences as i64)),
        ])
    }
}

/// Classify a table; refuses a non-square table, a zero-status relation that
/// is not an equivalence, or a candidate equivalence on which descent and
/// containment disagree.
pub fn classify(table: &[Vec<i64>], zeros: &BTreeSet<i64>) -> Result<Classification, String> {
    let n = table.len();
    if table.iter().any(|row| row.len() != n) {
        return Err("Square difference table required".to_string());
    }
    let zero: Relation = table.iter().map(|row| row.iter().map(|v| zeros.contains(v)).collect()).collect();
    if !is_equivalence(&zero) {
        return Err("Zero-status is not an equivalence".to_string());
    }
    let classes: BTreeSet<Vec<usize>> = (0..n).map(|x| (0..n).filter(|&y| zero[x][y]).collect()).collect();
    let mut checked = 0;
    for candidate in equivalences(n) {
        let contained = (0..n).all(|x| (0..n).all(|y| !candidate[x][y] || zero[x][y]));
        if descends(&zero, &candidate) != contained {
            return Err("Zero-status descent/containment disagreement".to_string());
        }
        checked += 1;
    }
    Ok(Classification {
        classes: classes.len(),
        exact_descends: descends(table, &zero),
        zero_status_descends: descends(&zero, &zero),
        candidate_equivalences: checked,
    })
}

/// Classify a declared case, optionally with a replaced table or zero set,
/// and refuse if the class count or exact descent differs from the declared one.
pub fn check_fixture(name: &str, table: Option<&[Vec<i64>]>, zeros: Option<&BTreeSet<i64>>) -> Result<Classification, String> {
    let all = fixtures();
    let fixture = all.iter().find(|f| f.name == name).ok_or_else(|| format!("Unknown fixture: {name}"))?;
    let result = classify(table.unwrap_or(&fixture.table), zeros.unwrap_or(&fixture.zeros))?;
    if result.classes != fixture.classes || result.exact_descends != fixture.exact_descends {
        return Err(format!("Fixture classification changed: {name}"));
    }
    Ok(result)
}

/// The report the binary prints: one classification per declared case.
pub fn report() -> Result<J, String> {
    let mut items = Vec::new();
    for fixture in fixtures() {
        items.push((fixture.name.to_string(), check_fixture(fixture.name, None, None)?.to_json()));
    }
    Ok(J::Obj(items))
}
