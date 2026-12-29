//! DER-16215 (`ORBITCALIBRATION`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/OrbitCalibration.lean`.
//! The Lean file is not changed. `calibrated_scale` is not this node.
//! `apply` is `DisjointMatrix.applyM`, the same product as
//! `disjoint_matrix::apply`. This census does not build a second product.
//! It does not range over every integer panel, every integer direction,
//! or every price. No floating value is formed. Overflow is a failed
//! check, not a wrapped success.
//!
//! A panel has `cycles` rows and `orbits` columns. Both run through
//! `0`, `1`, and `2`. Entries lie in `-1, 0, 1`, the same shape family
//! as the DER-16213 census. A direction coordinate lies in `-1, 0, 1`.
//! `Fits` means `apply` of the weight equals the price on every cycle.
//! The only price columns formed here are `apply` of a tested weight
//! and `apply` of a constant unit. `Separates` on the box means every
//! invisible direction in the box is the zero vector. That does not
//! decide `Separates` for every integer direction.
//!
//! Task: on each panel, count whether every invisible box direction is
//! zero. For every invisible box direction `v`, check that
//! `y_i = |v_i| + 1` and `x_i = y_i + v_i` are strictly positive, that
//! `x - y = v`, and that `apply x` equals `apply y` on every cycle.
//! On a panel that separates on the box, the only such direction is
//! zero, so those two profiles agree. For each unit in `-1, 0, 1`, a
//! weight whose residual against that unit lies in the box, and that
//! fits `apply` of the constant unit, equals the unit on every orbit
//! when the panel separates on the box. On the row `(1, -1)`, the
//! nonzero direction `(1, 1)` is invisible, and the shifted weight fits
//! the same column without equaling the unit.
//! Comparison class: cycle counts `0` through `2`, orbit counts `0`
//! through `2`, and entries in `-1, 0, 1`. There are `107` panels, the
//! DER-16213 family. Direction coordinates lie in `-1, 0, 1`. That is
//! `861` panel-direction rows. `61` panels separate on the box. `217`
//! box directions are invisible, and `110` of those are nonzero.
//! Cost measure: one entry slot of one panel, at most `4`, and the
//! class has `363`; one box direction of one panel, and the class has
//! `861`; one positive profile pair for each invisible box direction,
//! and there are `217`; one unit-residual weight on a box-separating
//! panel, `3` units times the box, and there are `1395` such rows.
//! A third cycle is not a row. A third orbit is not a row. An entry of
//! `2` is not a row. A direction coordinate of `2` is not a row. A price
//! that is not `apply` of a tested weight or of a constant unit is not
//! a row. `calibrated_scale` is not a row of this node.

use super::disjoint_matrix::{apply, census_vectors, matrix_from_code, matrix_in_census, DIM_MAX};

/// Greatest cycle count and orbit count in the comparison class.
pub const DIM_LIMIT: usize = DIM_MAX;

/// Shapes `(cycles, orbits)` with both counts from `0` through `2`.
pub const SHAPES: u32 = 9;

/// Panels in the comparison class. Same family as DER-16213.
pub const MATRICES: u32 = 107;

/// Sum of `cycles * orbits` over the comparison class.
pub const ENTRY_SLOTS: u32 = 363;

/// Panel-direction rows. Directions have coordinates in `-1, 0, 1`.
pub const DIRECTION_ROWS: u32 = 861;

/// Panels on which every invisible box direction is zero.
pub const SEPARATING: u32 = 61;

/// Panels with a nonzero invisible box direction.
pub const NOT_SEPARATING: u32 = 46;

/// Invisible box directions, including the zero direction of each panel.
pub const INVISIBLE_DIRECTIONS: u32 = 217;

/// Invisible box directions that are not zero.
pub const NONZERO_INVISIBLE: u32 = 110;

/// Positive profile pairs built from invisible box directions.
pub const POSITIVE_PAIRS: u32 = 217;

/// Box-separating panels on which that zero pair agrees.
pub const PROFILES_AGREE: u32 = 61;

/// Unit-residual rows on the box-separating panels. Three units.
pub const UNIT_ROWS: u32 = 1395;

/// Those rows whose weight fits `apply` of the constant unit.
pub const UNIT_FITS: u32 = 183;

/// Units used by the box form of `unit_price_selects`.
pub const UNITS: [i32; 3] = [-1, 0, 1];

/// One non-separating panel inside the class: one cycle, two orbits.
pub const DEPENDENT_ROW: [i32; 2] = [1, -1];

/// A nonzero box direction invisible to `DEPENDENT_ROW`.
pub const INVISIBLE_SHIFT: [i32; 2] = [1, 1];

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub shapes: u32,
    pub matrices: u32,
    pub entry_slots: u32,
    pub direction_rows: u32,
    pub separating: u32,
    pub not_separating: u32,
    pub invisible_directions: u32,
    pub nonzero_invisible: u32,
    pub positive_pairs: u32,
    pub profiles_agree: u32,
    pub unit_rows: u32,
    pub unit_fits: u32,
    pub witness: bool,
}

/// `true` when every coordinate lies in `-1, 0, 1` and the length is at most `2`.
pub fn direction_in_box(direction: &[i32]) -> bool {
    direction.len() <= DIM_LIMIT
        && direction
            .iter()
            .all(|coord| *coord == -1 || *coord == 0 || *coord == 1)
}

fn is_zero(direction: &[i32]) -> bool {
    direction.iter().all(|coord| *coord == 0)
}

/// Lean's strictly positive pair for one box direction.
/// `y_i = |v_i| + 1` and `x_i = y_i + v_i`.
pub fn positive_profiles(direction: &[i32]) -> Option<(Vec<i32>, Vec<i32>)> {
    if !direction_in_box(direction) {
        return None;
    }
    let mut profile_x = Vec::with_capacity(direction.len());
    let mut profile_y = Vec::with_capacity(direction.len());
    for &coord in direction {
        let abs = coord.checked_abs()?;
        let y_i = abs.checked_add(1)?;
        let x_i = y_i.checked_add(coord)?;
        if y_i <= 0 || x_i <= 0 {
            return None;
        }
        if x_i.checked_sub(y_i)? != coord {
            return None;
        }
        profile_x.push(x_i);
        profile_y.push(y_i);
    }
    Some((profile_x, profile_y))
}

fn shift_weight(unit: i32, residual: &[i32]) -> Option<Vec<i32>> {
    let mut weight = Vec::with_capacity(residual.len());
    for &coord in residual {
        weight.push(unit.checked_add(coord)?);
    }
    Some(weight)
}

/// `apply(weight) - apply(column) = apply(residual)`, using the same product.
fn gap_matches(weight_image: &[i32], column_image: &[i32], residual_image: &[i32]) -> Option<bool> {
    if weight_image.len() != column_image.len() || column_image.len() != residual_image.len() {
        return Some(false);
    }
    for index in 0..weight_image.len() {
        let difference = weight_image[index].checked_sub(column_image[index])?;
        if difference != residual_image[index] {
            return Some(false);
        }
    }
    Some(true)
}

/// The row `(1, -1)` hides `(1, 1)`. The shifted weights fit one shared column.
pub fn dependent_row_is_counterexample() -> Option<bool> {
    let cycles = 1usize;
    let orbits = 2usize;
    if !matrix_in_census(cycles, orbits, &DEPENDENT_ROW) || !direction_in_box(&INVISIBLE_SHIFT) {
        return Some(false);
    }
    if is_zero(&INVISIBLE_SHIFT) {
        return Some(false);
    }
    let shift_image = apply(&DEPENDENT_ROW, cycles, orbits, &INVISIBLE_SHIFT)?;
    if shift_image.iter().any(|coord| *coord != 0) {
        return Some(false);
    }
    let (profile_x, profile_y) = positive_profiles(&INVISIBLE_SHIFT)?;
    if profile_x == profile_y {
        return Some(false);
    }
    let price_x = apply(&DEPENDENT_ROW, cycles, orbits, &profile_x)?;
    let price_y = apply(&DEPENDENT_ROW, cycles, orbits, &profile_y)?;
    if price_x != price_y {
        return Some(false);
    }
    for unit in UNITS {
        let weight = shift_weight(unit, &INVISIBLE_SHIFT)?;
        let column = vec![unit; orbits];
        if weight == column {
            return Some(false);
        }
        let price_w = apply(&DEPENDENT_ROW, cycles, orbits, &weight)?;
        let price_u = apply(&DEPENDENT_ROW, cycles, orbits, &column)?;
        if price_w != price_u {
            return Some(false);
        }
    }
    Some(true)
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn orbit_calibration_census() -> Option<Census> {
    let mut census = Census {
        shapes: 0,
        matrices: 0,
        entry_slots: 0,
        direction_rows: 0,
        separating: 0,
        not_separating: 0,
        invisible_directions: 0,
        nonzero_invisible: 0,
        positive_pairs: 0,
        profiles_agree: 0,
        unit_rows: 0,
        unit_fits: 0,
        witness: false,
    };
    for cycles in 0..=DIM_LIMIT {
        for orbits in 0..=DIM_LIMIT {
            census.shapes = census.shapes.checked_add(1)?;
            let slots = u32::try_from(cycles).ok()?.checked_mul(u32::try_from(orbits).ok()?)?;
            let count = 3u32.checked_pow(slots)?;
            let directions = census_vectors(orbits);
            if directions.len() != 3usize.pow(u32::try_from(orbits).ok()?) {
                return None;
            }
            for code in 0..count {
                let entries = matrix_from_code(cycles, orbits, code)?;
                if !matrix_in_census(cycles, orbits, &entries) {
                    return None;
                }
                census.matrices = census.matrices.checked_add(1)?;
                census.entry_slots = census.entry_slots.checked_add(slots)?;
                let mut separates = true;
                let mut zero_agrees = false;
                for direction in &directions {
                    if !direction_in_box(direction) || direction.len() != orbits {
                        return None;
                    }
                    census.direction_rows = census.direction_rows.checked_add(1)?;
                    let image = apply(&entries, cycles, orbits, direction)?;
                    if image.len() != cycles || image.iter().any(|coord| *coord != 0) {
                        continue;
                    }
                    census.invisible_directions = census.invisible_directions.checked_add(1)?;
                    let (profile_x, profile_y) = positive_profiles(direction)?;
                    let price_x = apply(&entries, cycles, orbits, &profile_x)?;
                    let price_y = apply(&entries, cycles, orbits, &profile_y)?;
                    if price_x != price_y {
                        return None;
                    }
                    census.positive_pairs = census.positive_pairs.checked_add(1)?;
                    if is_zero(direction) {
                        if profile_x != profile_y {
                            return None;
                        }
                        zero_agrees = true;
                    } else {
                        if profile_x == profile_y {
                            return None;
                        }
                        separates = false;
                        census.nonzero_invisible = census.nonzero_invisible.checked_add(1)?;
                    }
                }
                if !zero_agrees {
                    return None;
                }
                if separates {
                    census.separating = census.separating.checked_add(1)?;
                    census.profiles_agree = census.profiles_agree.checked_add(1)?;
                    for unit in UNITS {
                        let column = vec![unit; orbits];
                        for residual in &directions {
                            census.unit_rows = census.unit_rows.checked_add(1)?;
                            let weight = shift_weight(unit, residual)?;
                            let price_w = apply(&entries, cycles, orbits, &weight)?;
                            let price_u = apply(&entries, cycles, orbits, &column)?;
                            let price_r = apply(&entries, cycles, orbits, residual)?;
                            if gap_matches(&price_w, &price_u, &price_r)? != true {
                                return None;
                            }
                            if price_w == price_u {
                                if weight != column {
                                    return None;
                                }
                                census.unit_fits = census.unit_fits.checked_add(1)?;
                            }
                        }
                    }
                } else {
                    census.not_separating = census.not_separating.checked_add(1)?;
                }
                if cycles == 1 && orbits == 2 && entries == DEPENDENT_ROW {
                    if separates {
                        return None;
                    }
                    census.witness = true;
                }
            }
        }
    }
    if !census.witness || dependent_row_is_counterexample()? != true {
        return None;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::super::disjoint_matrix::{self, matrix_in_census};
    use super::*;

    fn add(total: u32, step: u32) -> u32 {
        total.checked_add(step).expect("closed form fits")
    }

    fn mul(left: u32, right: u32) -> u32 {
        left.checked_mul(right).expect("closed form fits")
    }

    /// Matrices, separating panels, direction rows, entry slots, and unit rows.
    fn closed_form() -> (u32, u32, u32, u32, u32) {
        let mut matrices = 0u32;
        let mut separating = 0u32;
        let mut directions = 0u32;
        let mut slots_total = 0u32;
        let mut unit_rows = 0u32;
        for cycles in 0u32..=DIM_LIMIT as u32 {
            for orbits in 0u32..=DIM_LIMIT as u32 {
                let slots = mul(cycles, orbits);
                let count = 3u32.checked_pow(slots).expect("shape in range");
                let dirs = 3u32.checked_pow(orbits).expect("shape in range");
                matrices = add(matrices, count);
                directions = add(directions, mul(count, dirs));
                slots_total = add(slots_total, mul(count, slots));
                let sep = if orbits == 0 {
                    count
                } else if cycles == 0 {
                    0
                } else if orbits == 1 {
                    count.checked_sub(1).expect("zero column is one panel")
                } else if cycles == 1 {
                    0
                } else {
                    mul(8, 6)
                };
                separating = add(separating, sep);
                unit_rows = add(unit_rows, mul(mul(sep, 3), dirs));
            }
        }
        (matrices, separating, directions, slots_total, unit_rows)
    }

    #[test]
    fn orbit_calibration_census_counts() {
        let (matrices, separating, directions, slots_total, unit_rows) = closed_form();
        assert_eq!(matrices, MATRICES);
        assert_eq!(matrices, disjoint_matrix::ROWS);
        assert_eq!(separating, SEPARATING);
        assert_eq!(matrices - separating, NOT_SEPARATING);
        assert_eq!(directions, DIRECTION_ROWS);
        assert_eq!(slots_total, ENTRY_SLOTS);
        assert_eq!(slots_total, disjoint_matrix::ENTRY_SLOTS);
        assert_eq!(unit_rows, UNIT_ROWS);
        assert_eq!(SHAPES, 9);

        let census = orbit_calibration_census().expect("census identities hold");
        assert_eq!(census.shapes, SHAPES);
        assert_eq!(census.matrices, MATRICES);
        assert_eq!(census.entry_slots, ENTRY_SLOTS);
        assert_eq!(census.direction_rows, DIRECTION_ROWS);
        assert_eq!(census.separating, SEPARATING);
        assert_eq!(census.not_separating, NOT_SEPARATING);
        assert_eq!(census.separating + census.not_separating, census.matrices);
        assert_eq!(census.invisible_directions, INVISIBLE_DIRECTIONS);
        assert_eq!(census.nonzero_invisible, NONZERO_INVISIBLE);
        assert_eq!(
            census.invisible_directions,
            census.matrices + census.nonzero_invisible
        );
        assert_eq!(census.positive_pairs, POSITIVE_PAIRS);
        assert_eq!(census.positive_pairs, census.invisible_directions);
        assert_eq!(census.profiles_agree, PROFILES_AGREE);
        assert_eq!(census.profiles_agree, census.separating);
        assert_eq!(census.unit_rows, UNIT_ROWS);
        assert_eq!(census.unit_fits, UNIT_FITS);
        assert_eq!(census.unit_fits, mul(census.separating, 3));
        assert!(census.witness);

        let (profile_x, profile_y) = positive_profiles(&INVISIBLE_SHIFT).expect("shift in the box");
        assert_eq!(profile_y, vec![2, 2]);
        assert_eq!(profile_x, vec![3, 3]);
        let price = apply(&DEPENDENT_ROW, 1, 2, &profile_y).expect("price column");
        assert_eq!(price, apply(&DEPENDENT_ROW, 1, 2, &profile_x).expect("same column"));
        assert_eq!(price, vec![0]);
        let weight = vec![2, 2];
        let unit_column = vec![1, 1];
        assert_ne!(weight, unit_column);
        assert_eq!(
            apply(&DEPENDENT_ROW, 1, 2, &weight).expect("shifted weight"),
            apply(&DEPENDENT_ROW, 1, 2, &unit_column).expect("constant unit")
        );
        assert_eq!(dependent_row_is_counterexample(), Some(true));
    }

    /// A third cycle, a third orbit, an entry of `2`, and a coordinate of `2` are not rows.
    #[test]
    fn orbit_calibration_outside_rows_are_not_counted() {
        assert!(!matrix_in_census(3, 1, &[0, 0, 0]));
        assert!(!matrix_in_census(1, 3, &[0, 0, 0]));
        assert!(!matrix_in_census(1, 1, &[2]));
        assert!(matrix_from_code(3, 0, 0).is_none());
        assert!(!direction_in_box(&[2]));
        assert!(!direction_in_box(&[1, 2]));
        assert!(!direction_in_box(&[0, 0, 1]));
        assert!(positive_profiles(&[2]).is_none());
        assert!(positive_profiles(&[1, 0, -1]).is_none());
        assert!(matrix_in_census(1, 2, &DEPENDENT_ROW));
        assert!(direction_in_box(&INVISIBLE_SHIFT));
    }
}
