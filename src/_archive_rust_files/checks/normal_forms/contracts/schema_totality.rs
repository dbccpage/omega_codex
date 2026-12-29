//! Non-destructive null-totality fences for declared schemas.
//!
//! Ports `normal_forms/schema_totality.py`. The Python reads declared column
//! metadata by executing a schema script in an in-memory SQLite database,
//! checks the live tables, and installs `BEFORE INSERT/UPDATE` triggers whose
//! `WHEN` clause is the row fence. SQLite execution is out of scope for this
//! crate, so here:
//!
//! - declarations are given as [`ColumnInfo`] rows (`PRAGMA table_info`);
//!   [`normal_forms_schema_declarations`] holds those of `normal_forms_schema.sql`;
//! - [`row_fence`] produces the same SQL predicate text as `_row_fence`;
//! - [`install_totality_fences`] runs the same checks over an in-memory
//!   [`TableState`] map and returns one [`TotalityFence`] per fenced table,
//!   whose [`TotalityFence::rejects`] evaluates the fence on one row.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// `SchemaContractError`: a structural defect, never a mathematical proof or
/// obstruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaContractError(pub String);

impl fmt::Display for SchemaContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for SchemaContractError {}

/// One row of `PRAGMA table_info`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnInfo {
    /// Column position.
    pub cid: i64,
    /// Column name.
    pub name: String,
    /// Declared type, such as `INTEGER`.
    pub decl_type: String,
    /// The `NOT NULL` flag.
    pub notnull: bool,
    /// Default value text.
    pub default: Option<String>,
    /// Position in the primary key (0 when not part of it).
    pub pk: i64,
}

impl ColumnInfo {
    /// Builds one column row.
    pub fn new(cid: i64, name: &str, decl_type: &str, notnull: bool, default: Option<&str>, pk: i64) -> Self {
        ColumnInfo {
            cid,
            name: name.to_string(),
            decl_type: decl_type.to_string(),
            notnull,
            default: default.map(str::to_string),
            pk,
        }
    }
}

/// `quote(name)`: a double-quoted SQL identifier.
pub fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

/// `total_columns(info)`: the columns that may never hold NULL.
///
/// A lone `INTEGER PRIMARY KEY` aliases the rowid (a NULL input allocates a
/// key), so it is not counted unless it is also declared `NOT NULL`.
pub fn total_columns(info: &[ColumnInfo]) -> Vec<String> {
    let single_pk = info.iter().filter(|r| r.pk != 0).count() == 1;
    info.iter()
        .filter(|r| r.notnull || (r.pk != 0 && !(single_pk && r.decl_type.to_uppercase() == "INTEGER")))
        .map(|r| r.name.clone())
        .collect()
}

/// Columns that must hold 0 or 1 in the tables that declare such flags.
pub fn binary_columns(table: &str) -> &'static [&'static str] {
    match table {
        "sales_cdc_log" => &["processed"],
        "extrema_repair_log" => &["is_destructive", "cochain_available", "recomputation_fallback_executed"],
        "quantile_repair_log" => &["within_tolerance", "recomputation_fallback_executed"],
        _ => &[],
    }
}

const CDC_VARIANT_COLUMNS: [&str; 5] = ["op_type", "old_region", "new_region", "old_amount", "new_amount"];

/// The CDC operations and the image columns each one protects.
pub const CDC_VARIANTS: [(&str, &[&str]); 3] = [
    ("INSERT", &["new_region", "new_amount"]),
    ("DELETE", &["old_region", "old_amount"]),
    ("UPDATE", &["old_region", "old_amount", "new_region", "new_amount"]),
];

fn has_cdc_variants(table: &str, names: &BTreeSet<&str>) -> bool {
    table == "sales_cdc_log" && CDC_VARIANT_COLUMNS.iter().all(|c| names.contains(c))
}

/// `_row_fence(table, info, prefix)`: the SQL predicate that is true for a
/// row breaking totality.
pub fn row_fence(table: &str, info: &[ColumnInfo], prefix: &str) -> String {
    let col = |name: &str| format!("{prefix}{}", quote(name));
    let mut clauses: Vec<String> = total_columns(info).iter().map(|c| format!("{} IS NULL", col(c))).collect();
    let names: BTreeSet<&str> = info.iter().map(|r| r.name.as_str()).collect();
    for name in binary_columns(table) {
        if names.contains(name) {
            clauses.push(format!("{} IS NULL OR {} NOT IN (0, 1)", col(name), col(name)));
        }
    }
    if has_cdc_variants(table, &names) {
        for (operation, fields) in CDC_VARIANTS {
            let missing: Vec<String> = fields.iter().map(|c| format!("{} IS NULL", col(c))).collect();
            clauses.push(format!(
                "({} IS NOT DISTINCT FROM '{operation}' AND ({}))",
                col("op_type"),
                missing.join(" OR ")
            ));
        }
    }
    clauses.join(" OR ")
}

/// One SQL value as stored.
#[derive(Clone, Debug, PartialEq)]
pub enum SqlValue {
    Null,
    Integer(i64),
    Real(f64),
    Text(String),
}

impl SqlValue {
    fn is_null(&self) -> bool {
        matches!(self, SqlValue::Null)
    }

    /// `value NOT IN (0, 1)` for a non-NULL value (text never equals an integer).
    fn not_binary(&self) -> bool {
        match self {
            SqlValue::Integer(i) => *i != 0 && *i != 1,
            SqlValue::Real(f) => *f != 0.0 && *f != 1.0,
            _ => true,
        }
    }
}

/// One row: column name to value. A missing column reads as NULL.
pub type SqlRow = BTreeMap<String, SqlValue>;

/// The live shape and body of one table.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TableState {
    /// Column names present in the live table.
    pub columns: Vec<String>,
    /// Stored rows.
    pub rows: Vec<SqlRow>,
}

/// The trigger pair installed on one table (`nf_totality_<table>_insert` and
/// `_update`), as an evaluable predicate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TotalityFence {
    /// The table name.
    pub table: String,
    /// The declared columns.
    pub info: Vec<ColumnInfo>,
}

impl TotalityFence {
    /// The `WHEN` clause of the triggers (`_row_fence(table, info, "NEW.")`).
    pub fn when_clause(&self) -> String {
        row_fence(&self.table, &self.info, "NEW.")
    }

    /// The trigger names.
    pub fn trigger_names(&self) -> [String; 2] {
        [format!("nf_totality_{}_insert", self.table), format!("nf_totality_{}_update", self.table)]
    }

    /// The `CREATE TRIGGER` statements, as the Python issues them.
    pub fn trigger_sql(&self) -> Vec<String> {
        ["INSERT", "UPDATE"]
            .iter()
            .map(|op| {
                format!(
                    "CREATE TRIGGER {} BEFORE {op} ON {} WHEN {} BEGIN SELECT RAISE(ABORT, 'null protected fact'); END",
                    quote(&format!("nf_totality_{}_{}", self.table, op.to_lowercase())),
                    quote(&self.table),
                    self.when_clause()
                )
            })
            .collect()
    }

    /// True when the fence predicate holds for `row` (the trigger would abort).
    pub fn rejects(&self, row: &SqlRow) -> bool {
        let get = |name: &str| row.get(name).cloned().unwrap_or(SqlValue::Null);
        if total_columns(&self.info).iter().any(|c| get(c).is_null()) {
            return true;
        }
        let names: BTreeSet<&str> = self.info.iter().map(|r| r.name.as_str()).collect();
        for name in binary_columns(&self.table) {
            if names.contains(name) {
                let v = get(name);
                if v.is_null() || v.not_binary() {
                    return true;
                }
            }
        }
        if has_cdc_variants(&self.table, &names) {
            let op = get("op_type");
            for (operation, fields) in CDC_VARIANTS {
                if op == SqlValue::Text(operation.to_string()) && fields.iter().any(|c| get(c).is_null()) {
                    return true;
                }
            }
        }
        false
    }

    /// Runs the fence on a row about to be written: `Err("null protected fact")`
    /// when the trigger would abort.
    pub fn admit(&self, row: &SqlRow) -> Result<(), String> {
        if self.rejects(row) {
            Err("null protected fact".to_string())
        } else {
            Ok(())
        }
    }
}

/// `install_totality_fences(conn, schema_sql)` over in-memory tables.
///
/// For each declared table: the live table must exist and carry every total
/// column; existing rows must pass the fence (no data is copied or coerced);
/// then the fence is installed. On any defect nothing is installed.
pub fn install_totality_fences(
    declarations: &[(String, Vec<ColumnInfo>)],
    live: &BTreeMap<String, TableState>,
) -> Result<Vec<TotalityFence>, SchemaContractError> {
    let mut fences = Vec::new();
    for (table, info) in declarations {
        let required = total_columns(info);
        let actual: BTreeSet<&str> = live
            .get(table)
            .map(|t| t.columns.iter().map(String::as_str).collect())
            .unwrap_or_default();
        if actual.is_empty() || !required.iter().all(|c| actual.contains(c.as_str())) {
            return Err(SchemaContractError(format!("{table}: missing declared columns")));
        }
        if required.is_empty() {
            continue;
        }
        let fence = TotalityFence { table: table.clone(), info: info.clone() };
        if live[table].rows.iter().any(|r| fence.rejects(r)) {
            return Err(SchemaContractError(format!(
                "{table}: legacy NULL or invalid protected fact; repair explicitly"
            )));
        }
        fences.push(fence);
    }
    Ok(fences)
}

/// The declared columns of every table in `normal_forms_schema.sql`, in the
/// order `tables()` lists them (by name), as `PRAGMA table_info` reports them.
pub fn normal_forms_schema_declarations() -> Vec<(String, Vec<ColumnInfo>)> {
    type C = ColumnInfo;
    let t = |name: &str, cols: Vec<ColumnInfo>| (name.to_string(), cols);
    vec![
        t("base_sales", vec![
            C::new(0, "sale_id", "INTEGER", false, None, 1),
            C::new(1, "region", "TEXT", true, None, 0),
            C::new(2, "amount", "REAL", true, None, 0),
        ]),
        t("consulting_fill2", vec![
            C::new(0, "consultant_id", "TEXT", true, None, 1),
            C::new(1, "company_id", "TEXT", true, None, 2),
            C::new(2, "product_id", "TEXT", true, None, 3),
        ]),
        t("courses_2nf", vec![
            C::new(0, "course_code", "TEXT", true, None, 1),
            C::new(1, "course_title", "TEXT", true, None, 0),
        ]),
        t("extrema_repair_log", vec![
            C::new(0, "repair_id", "INTEGER", false, None, 1),
            C::new(1, "region", "TEXT", true, None, 0),
            C::new(2, "op_type", "TEXT", true, None, 0),
            C::new(3, "affected_amount", "REAL", false, None, 0),
            C::new(4, "is_destructive", "INTEGER", true, None, 0),
            C::new(5, "cochain_available", "INTEGER", true, None, 0),
            C::new(6, "terminal_route", "TEXT", true, None, 0),
            C::new(7, "old_min", "REAL", false, None, 0),
            C::new(8, "new_min", "REAL", false, None, 0),
            C::new(9, "old_max", "REAL", false, None, 0),
            C::new(10, "new_max", "REAL", false, None, 0),
            C::new(11, "recomputation_fallback_executed", "INTEGER", true, Some("0"), 0),
        ]),
        t("instructor_languages_4nf", vec![
            C::new(0, "instructor_id", "INTEGER", true, None, 1),
            C::new(1, "language", "TEXT", true, None, 2),
        ]),
        t("instructor_skills_4nf", vec![
            C::new(0, "instructor_id", "INTEGER", true, None, 1),
            C::new(1, "skill", "TEXT", true, None, 2),
        ]),
        t("instructors_bcnf", vec![
            C::new(0, "instructor_id", "INTEGER", false, None, 1),
            C::new(1, "instructor_office", "TEXT", true, None, 0),
        ]),
        t("parity_counterexample_4tuple", vec![
            C::new(0, "a", "INTEGER", true, None, 1),
            C::new(1, "b", "INTEGER", true, None, 2),
            C::new(2, "c", "INTEGER", true, None, 3),
        ]),
        t("quantile_repair_log", vec![
            C::new(0, "repair_id", "INTEGER", false, None, 1),
            C::new(1, "region", "TEXT", true, None, 0),
            C::new(2, "op_type", "TEXT", true, None, 0),
            C::new(3, "affected_amount", "REAL", false, None, 0),
            C::new(4, "estimated_median", "REAL", false, None, 0),
            C::new(5, "true_median", "REAL", false, None, 0),
            C::new(6, "error_delta", "REAL", false, None, 0),
            C::new(7, "tolerance", "REAL", false, None, 0),
            C::new(8, "within_tolerance", "INTEGER", true, None, 0),
            C::new(9, "terminal_route", "TEXT", true, None, 0),
            C::new(10, "recomputation_fallback_executed", "INTEGER", true, Some("0"), 0),
        ]),
        t("region_extremum_cochain", vec![
            C::new(0, "region", "TEXT", true, None, 1),
            C::new(1, "amount", "REAL", true, None, 2),
            C::new(2, "frequency", "INTEGER", true, Some("1"), 0),
        ]),
        t("region_quantile_cochain", vec![
            C::new(0, "region", "TEXT", true, None, 1),
            C::new(1, "bucket_id", "INTEGER", true, None, 2),
            C::new(2, "lower_bound", "REAL", true, None, 0),
            C::new(3, "upper_bound", "REAL", true, None, 0),
            C::new(4, "count", "INTEGER", true, Some("0"), 0),
        ]),
        t("region_sales_cache", vec![
            C::new(0, "region", "TEXT", true, None, 1),
            C::new(1, "total_sales", "REAL", true, None, 0),
            C::new(2, "sale_count", "INTEGER", true, None, 0),
            C::new(3, "min_amount", "REAL", false, None, 0),
            C::new(4, "max_amount", "REAL", false, None, 0),
            C::new(5, "median_amount", "REAL", false, None, 0),
        ]),
        t("sales_cdc_log", vec![
            C::new(0, "cdc_id", "INTEGER", false, None, 1),
            C::new(1, "op_type", "TEXT", true, None, 0),
            C::new(2, "sale_id", "INTEGER", true, None, 0),
            C::new(3, "old_region", "TEXT", false, None, 0),
            C::new(4, "new_region", "TEXT", false, None, 0),
            C::new(5, "old_amount", "REAL", false, None, 0),
            C::new(6, "new_amount", "REAL", false, None, 0),
            C::new(7, "processed", "INTEGER", true, Some("0"), 0),
        ]),
        t("student_enrollments_1nf", vec![
            C::new(0, "student_id", "INTEGER", true, None, 1),
            C::new(1, "student_name", "TEXT", true, None, 0),
            C::new(2, "course_code", "TEXT", true, None, 2),
            C::new(3, "course_title", "TEXT", true, None, 0),
            C::new(4, "instructor_id", "INTEGER", true, None, 0),
            C::new(5, "instructor_office", "TEXT", true, None, 0),
        ]),
        t("student_gpa_6nf", vec![
            C::new(0, "student_id", "INTEGER", false, None, 1),
            C::new(1, "gpa", "REAL", true, None, 0),
        ]),
        t("student_names_6nf", vec![
            C::new(0, "student_id", "INTEGER", false, None, 1),
            C::new(1, "student_name", "TEXT", true, None, 0),
        ]),
        t("student_records_0nf", vec![
            C::new(0, "student_id", "INTEGER", false, None, 1),
            C::new(1, "student_name", "TEXT", true, None, 0),
            C::new(2, "course_list_csv", "TEXT", true, None, 0),
        ]),
        t("student_registrations_2nf", vec![
            C::new(0, "student_id", "INTEGER", true, None, 1),
            C::new(1, "course_code", "TEXT", true, None, 2),
            C::new(2, "instructor_id", "INTEGER", true, None, 0),
            C::new(3, "instructor_office", "TEXT", true, None, 0),
        ]),
        t("student_registrations_bcnf", vec![
            C::new(0, "student_id", "INTEGER", true, None, 1),
            C::new(1, "course_code", "TEXT", true, None, 2),
            C::new(2, "instructor_id", "INTEGER", true, None, 0),
        ]),
        t("students_2nf", vec![
            C::new(0, "student_id", "INTEGER", false, None, 1),
            C::new(1, "student_name", "TEXT", true, None, 0),
        ]),
    ]
}
