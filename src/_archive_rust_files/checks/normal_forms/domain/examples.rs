//! Textbook schemas used by the normal-form lessons.
//!
//! Ports `normal_forms/domain/examples.py`.

use super::error::DomainResult;
use super::relational::{
    attr_set, check_2nf, check_3nf, check_bcnf, check_dependency_preservation, check_lossless_decomposition,
    FunctionalDependency, RelationalSchema,
};

fn fd(det: &str, dep: &str) -> FunctionalDependency {
    FunctionalDependency::from_str(det, dep).expect("example dependencies have nonempty sides")
}

/// OrderId determines OrderDate, and the key is (OrderId, LineNo).
pub fn order_line() -> RelationalSchema {
    RelationalSchema::new(
        attr_set(["OrderId", "LineNo", "OrderDate"]),
        [fd("OrderId,LineNo", "OrderDate"), fd("OrderId", "OrderDate")].into_iter().collect(),
    )
}

/// SJ -> T and T -> J. Third normal form holds; Boyce-Codd normal form does not.
pub fn street_journal_title() -> RelationalSchema {
    RelationalSchema::new(attr_set(["S", "J", "T"]), [fd("S,J", "T"), fd("T", "J")].into_iter().collect())
}

/// Heath split into (T, J) and (S, T): `(lossless, preserves SJ -> T)`.
pub fn street_journal_title_split() -> DomainResult<(bool, bool)> {
    let schema = street_journal_title();
    let pieces = [attr_set(["T", "J"]), attr_set(["S", "T"])];
    let (lossless, _) = check_lossless_decomposition(&schema, &pieces)?;
    let (preserved, _) = check_dependency_preservation(&schema, &pieces);
    Ok((lossless, preserved))
}

/// The order-line schema fails 2NF.
pub fn order_line_fails_second_normal_form() -> bool {
    !check_2nf(&order_line()).0
}

/// The street-journal-title schema passes 3NF and fails BCNF.
pub fn street_journal_title_passes_third_and_fails_boyce_codd() -> bool {
    let schema = street_journal_title();
    check_3nf(&schema).0 && !check_bcnf(&schema).0
}
