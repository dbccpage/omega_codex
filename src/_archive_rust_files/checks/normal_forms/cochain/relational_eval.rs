//! 0NF flattening and the 5NF instance join witness.
//!
//! Ports relational_eval.py. The SQL views `consulting_shell2` (join of the
//! three binary projections of `consulting_fill2`) and
//! `consulting_spurious_tuples` (shell EXCEPT fill, distinct and sorted as
//! SQLite returns a compound EXCEPT) are computed directly.

use super::pyval::{py_strip, PyError};
use super::store::{Enrollment1nf, NormalFormsStore};
use std::collections::BTreeSet;

/// One flattened enrollment returned by `normalize_0nf_to_1nf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatEnrollment {
    pub student_id: i64,
    pub student_name: String,
    pub course_code: String,
}

/// Replace the 0NF and 1NF tables with `raw_records` and its flattening.
///
/// Rows come back in student_id order (the table scan order), one per
/// non-empty stripped course of the comma-separated list.
pub fn normalize_0nf_to_1nf(
    store: &mut NormalFormsStore,
    raw_records: &[(i64, &str, &str)],
) -> Result<Vec<FlatEnrollment>, PyError> {
    store.student_records_0nf.clear();
    store.student_enrollments_1nf.clear();
    for &(student_id, name, courses_csv) in raw_records {
        if store.student_records_0nf.contains_key(&student_id) {
            return Err(PyError::integrity("UNIQUE constraint failed: student_records_0nf.student_id"));
        }
        store.student_records_0nf.insert(student_id, (name.to_string(), courses_csv.to_string()));
    }
    let records: Vec<(i64, String, String)> =
        store.student_records_0nf.iter().map(|(key, (n, c))| (*key, n.clone(), c.clone())).collect();
    let mut flattened = Vec::new();
    for (student_id, name, csv) in records {
        for course in csv.split(',').map(py_strip).filter(|c| !c.is_empty()) {
            let key = (student_id, course.to_string());
            if store.student_enrollments_1nf.contains_key(&key) {
                return Err(PyError::integrity(
                    "UNIQUE constraint failed: student_enrollments_1nf.student_id, student_enrollments_1nf.course_code",
                ));
            }
            store.student_enrollments_1nf.insert(
                key,
                Enrollment1nf {
                    student_name: name.clone(),
                    course_title: format!("Title of {course}"),
                    instructor_id: 101,
                    instructor_office: "Hall 302".into(),
                },
            );
            flattened.push(FlatEnrollment { student_id, student_name: name.clone(), course_code: course.to_string() });
        }
    }
    Ok(flattened)
}

/// The dictionary `evaluate_5nf_project_join_integrity` returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinWitness5nf {
    pub fill2_count: usize,
    pub shell2_count: usize,
    pub spurious_tuples_count: usize,
    /// (consultant_id, company_id, product_id), sorted.
    pub spurious_tuples: Vec<(String, String, String)>,
    pub instance_obeys_declared_ternary_join: bool,
    /// Always `None`: an instance check is not a schema-level 5NF test.
    pub schema_in_5nf: Option<bool>,
    pub is_5nf_compliant: bool,
}

/// Instance witness for one ternary join dependency on consulting_fill2.
pub fn evaluate_5nf_project_join_integrity(
    store: &mut NormalFormsStore,
    fill2_tuples: &[(&str, &str, &str)],
) -> Result<JoinWitness5nf, PyError> {
    store.consulting_fill2.clear();
    for &(c, co, p) in fill2_tuples {
        if !store.consulting_fill2.insert((c.to_string(), co.to_string(), p.to_string())) {
            return Err(PyError::integrity(
                "UNIQUE constraint failed: consulting_fill2.consultant_id, consulting_fill2.company_id, consulting_fill2.product_id",
            ));
        }
    }
    let fill = &store.consulting_fill2;
    let cc: BTreeSet<(&str, &str)> = fill.iter().map(|(c, co, _)| (c.as_str(), co.as_str())).collect();
    let cp: BTreeSet<(&str, &str)> = fill.iter().map(|(_, co, p)| (co.as_str(), p.as_str())).collect();
    let prod: BTreeSet<(&str, &str)> = fill.iter().map(|(c, _, p)| (c.as_str(), p.as_str())).collect();
    let mut shell: Vec<(String, String, String)> = Vec::new();
    for &(c, co) in &cc {
        for &(co2, p) in &cp {
            if co == co2 && prod.contains(&(c, p)) {
                shell.push((c.to_string(), co.to_string(), p.to_string()));
            }
        }
    }
    let spurious: BTreeSet<(String, String, String)> = shell.iter().filter(|t| !fill.contains(*t)).cloned().collect();
    let fill2_count = fill.len();
    let shell2_count = shell.len();
    let obeys = spurious.is_empty() && shell2_count == fill2_count;
    Ok(JoinWitness5nf {
        fill2_count,
        shell2_count,
        spurious_tuples_count: spurious.len(),
        spurious_tuples: spurious.into_iter().collect(),
        instance_obeys_declared_ternary_join: obeys,
        schema_in_5nf: None,
        is_5nf_compliant: obeys,
    })
}
