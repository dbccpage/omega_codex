//! DER-16205 (`FIBRERADIUS`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/FibreRadius.lean`.
//! The Lean file is not changed. `positive_obstructs`, `centre_fits`,
//! `radius_lower`, and `finite_fibre_minimax` stay there. This census does
//! not range over every report table. It does not build a rational matrix
//! for `positive_obstructs`.
//!
//! Task: on each report table in the comparison class, take the centre to be
//! the midpoint of the least and greatest entry and the radius to be half
//! that width, and check that this centre fits. The empty table has centre
//! `0` and radius `0`. When the width is positive, check that no smaller
//! nonnegative budget fits. Comparison class: ordered lists of length `0`
//! through `3` whose entries are the seven reduced weights with numerator
//! from `-2` through `2` and denominator `1` or `2` (`-2/1`, `-1/1`, `-1/2`,
//! `0/1`, `1/2`, `1/1`, `2/1`). That is `400` tables and `1134` entries.
//! Cost measure: one least-and-greatest pass over those `1134` entries, one
//! midpoint and one half-width per table, and one fit comparison per entry.
//! On each of the `378` positive-width tables, one comparison of the width
//! with twice the radius. A fit at a nonnegative budget would require the
//! width to be at most twice that budget, so the equality rules out every
//! strictly smaller nonnegative budget. Those budgets are not enumerated.
//! Budget `0` is compared directly on each positive-width table. A list of
//! length `4` or greater is not a row. A rational pair that is not one of
//! the seven reduced weights is not a row. No floating value is formed.
//!
//! The imported Lean fixture `rp2_torsion_q_vs_z_gap` uses the dual witness
//! that is constantly `0`, so its dual value is `0`. It is not a witness for
//! `positive_obstructs`. This file does not rebuild it.

use crate::ExactRat;

/// Longest report table in the comparison class.
pub const TABLE_LEN_MAX: usize = 3;

/// Reduced rationals with numerator `-2` through `2` and denominator `1` or `2`.
pub const RATIONAL_WEIGHTS: [ExactRat; 7] = [
    ExactRat::new_reduced(-2, 1),
    ExactRat::new_reduced(-1, 1),
    ExactRat::new_reduced(-1, 2),
    ExactRat::new_reduced(0, 1),
    ExactRat::new_reduced(1, 2),
    ExactRat::new_reduced(1, 1),
    ExactRat::new_reduced(2, 1),
];

/// Counts for the report tables inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FibreCensus {
    pub weights: u8,
    pub tables: u32,
    pub entries: u32,
    pub tables_by_len: [u32; 4],
    pub max_len: u8,
    pub centre_fits: u32,
    pub zero_radius: u32,
    pub positive_width: u32,
    pub smaller_blocked: u32,
    pub width_matches: u32,
    pub empty_radius_zero: u8,
}

/// Centre, radius, and the fit checks for one table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TableAssess {
    pub centre: ExactRat,
    pub radius: ExactRat,
    pub centre_fits: bool,
    pub positive_width: bool,
    pub smaller_blocked: bool,
    pub width_matches: bool,
}

fn half(value: ExactRat) -> Option<ExactRat> {
    value.checked_mul(ExactRat::new_reduced(1, 2)).ok()
}

/// Least and greatest entry. `None` on the empty table.
pub fn least_and_greatest(table: &[ExactRat]) -> Option<(ExactRat, ExactRat)> {
    let mut entries = table.iter().copied();
    let first = entries.next()?;
    let mut least = first;
    let mut greatest = first;
    for entry in entries {
        if entry < least {
            least = entry;
        }
        if entry > greatest {
            greatest = entry;
        }
    }
    Some((least, greatest))
}

/// Midpoint of the least and greatest entry. The empty table is `0`.
///
/// This is `midVal`: least plus half the width. It is also half the sum.
/// The two spellings are required to agree.
pub fn centre(table: &[ExactRat]) -> Option<ExactRat> {
    let Some((least, greatest)) = least_and_greatest(table) else {
        return Some(ExactRat::zero());
    };
    let width = greatest.checked_sub(least).ok()?;
    let from_width = least.checked_add(half(width)?).ok()?;
    let from_sum = half(least.checked_add(greatest).ok()?)?;
    if from_width != from_sum {
        return None;
    }
    Some(from_width)
}

/// Half the width. The empty table has radius `0`.
pub fn radius(table: &[ExactRat]) -> Option<ExactRat> {
    let Some((least, greatest)) = least_and_greatest(table) else {
        return Some(ExactRat::zero());
    };
    half(greatest.checked_sub(least).ok()?)
}

/// Lean `fits`: every entry `t` satisfies `z ≤ t + r` and `t ≤ z + r`.
pub fn fits(table: &[ExactRat], centre: ExactRat, radius: ExactRat) -> bool {
    table.iter().copied().all(|entry| {
        let Ok(entry_plus) = entry.checked_add(radius) else {
            return false;
        };
        let Ok(centre_plus) = centre.checked_add(radius) else {
            return false;
        };
        centre <= entry_plus && entry <= centre_plus
    })
}

/// `true` when `hi - r` is strictly above `lo + r`, so no centre covers both
/// extremes at budget `r`.
pub fn extremes_uncovered(least: ExactRat, greatest: ExactRat, budget: ExactRat) -> Option<bool> {
    let lower_bound = greatest.checked_sub(budget).ok()?;
    let upper_bound = least.checked_add(budget).ok()?;
    Some(lower_bound > upper_bound)
}

/// Centre, radius, fit, and the positive-width block for one table.
///
/// `smaller_blocked` is the positive-width case of `radius_lower` on this
/// table: the width equals twice the radius, the centre fits, the sharp
/// extreme-covering bounds meet at that centre, and budget `0` leaves the
/// extremes uncovered. A nonnegative budget fits some centre only if twice
/// the budget is at least the width. The equality is one comparison. It does
/// not enumerate smaller budgets.
pub fn assess(table: &[ExactRat]) -> Option<TableAssess> {
    if table.is_empty() {
        let centre = ExactRat::zero();
        let radius = ExactRat::zero();
        return Some(TableAssess {
            centre,
            radius,
            centre_fits: fits(table, centre, radius),
            positive_width: false,
            smaller_blocked: false,
            width_matches: false,
        });
    }
    let (least, greatest) = least_and_greatest(table)?;
    let width = greatest.checked_sub(least).ok()?;
    let radius = half(width)?;
    let centre = centre(table)?;
    let twice = radius.checked_add(radius).ok()?;
    let width_matches = twice == width;
    let centre_fits = fits(table, centre, radius);
    let positive_width = width > ExactRat::zero();
    let sharp_lower = greatest.checked_sub(radius).ok()?;
    let sharp_upper = least.checked_add(radius).ok()?;
    let sharp_meets = sharp_lower == centre && sharp_upper == centre;
    let zero_blocked = extremes_uncovered(least, greatest, ExactRat::zero())?;
    let smaller_blocked =
        positive_width && width_matches && centre_fits && sharp_meets && zero_blocked;
    Some(TableAssess {
        centre,
        radius,
        centre_fits,
        positive_width,
        smaller_blocked,
        width_matches,
    })
}

/// Largest radius among the given tables. The empty family is `0`, as in
/// `largest` on an empty list of radii. One pair of tables is not a census
/// of every report family.
pub fn largest_radius(tables: &[&[ExactRat]]) -> Option<ExactRat> {
    let mut best = ExactRat::zero();
    for table in tables {
        let radius = radius(table)?;
        if radius > best {
            best = radius;
        }
    }
    Some(best)
}

fn record(census: &mut FibreCensus, table: &[ExactRat]) {
    census.tables = census.tables.saturating_add(1);
    census.entries = census
        .entries
        .saturating_add(u32::try_from(table.len()).unwrap_or(u32::MAX));
    census.max_len = census
        .max_len
        .max(u8::try_from(table.len()).unwrap_or(u8::MAX));
    if table.len() <= TABLE_LEN_MAX {
        census.tables_by_len[table.len()] =
            census.tables_by_len[table.len()].saturating_add(1);
    }
    let Some(assessed) = assess(table) else {
        return;
    };
    if assessed.centre_fits {
        census.centre_fits = census.centre_fits.saturating_add(1);
    }
    if assessed.radius == ExactRat::zero() {
        census.zero_radius = census.zero_radius.saturating_add(1);
    }
    if table.is_empty()
        && assessed.centre == ExactRat::zero()
        && assessed.radius == ExactRat::zero()
        && assessed.centre_fits
    {
        census.empty_radius_zero = 1;
    }
    if assessed.positive_width {
        census.positive_width = census.positive_width.saturating_add(1);
    }
    if assessed.smaller_blocked {
        census.smaller_blocked = census.smaller_blocked.saturating_add(1);
    }
    if assessed.width_matches {
        census.width_matches = census.width_matches.saturating_add(1);
    }
}

/// Report tables in the comparison class.
pub fn rational_census() -> FibreCensus {
    let mut census = FibreCensus {
        weights: u8::try_from(RATIONAL_WEIGHTS.len()).unwrap_or(u8::MAX),
        ..FibreCensus::default()
    };
    record(&mut census, &[]);
    for first in RATIONAL_WEIGHTS {
        record(&mut census, &[first]);
        for second in RATIONAL_WEIGHTS {
            record(&mut census, &[first, second]);
            for third in RATIONAL_WEIGHTS {
                record(&mut census, &[first, second, third]);
            }
        }
    }
    census
}

/// `true` when `num/den` is one of the seven reduced [`RATIONAL_WEIGHTS`].
pub fn rational_weight_in_census(num: i128, den: i128) -> bool {
    RATIONAL_WEIGHTS
        .iter()
        .any(|weight| weight.num() == num && weight.den() == den)
}

/// `true` when every entry is one of the seven reduced weights and the
/// length is at most [`TABLE_LEN_MAX`].
pub fn table_in_census(table: &[ExactRat]) -> bool {
    table.len() <= TABLE_LEN_MAX
        && table
            .iter()
            .all(|weight| rational_weight_in_census(weight.num(), weight.den()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fibre_radius_census() {
        assert_eq!(
            RATIONAL_WEIGHTS.map(|weight| (weight.num(), weight.den())),
            [(-2, 1), (-1, 1), (-1, 2), (0, 1), (1, 2), (1, 1), (2, 1)]
        );

        let census = rational_census();
        assert_eq!(census.weights, 7);
        assert_eq!(census.tables_by_len, [1, 7, 49, 343]);
        assert_eq!(census.tables, 1 + 7 + 49 + 343);
        assert_eq!(census.entries, 7 + 2 * 49 + 3 * 343);
        assert_eq!(census.max_len, 3);
        assert_eq!(census.centre_fits, census.tables);
        assert_eq!(census.zero_radius, 1 + 7 + 7 + 7);
        assert_eq!(census.positive_width, 42 + 336);
        assert_eq!(census.smaller_blocked, census.positive_width);
        assert_eq!(census.width_matches, census.tables - 1);
        assert_eq!(census.empty_radius_zero, 1);
        assert_eq!(census.zero_radius + census.positive_width, census.tables);

        assert_eq!(radius(&[]), Some(ExactRat::zero()));
        assert_eq!(centre(&[]), Some(ExactRat::zero()));
        assert!(fits(&[], ExactRat::zero(), ExactRat::zero()));

        let singleton = [ExactRat::new_reduced(1, 2)];
        assert_eq!(radius(&singleton), Some(ExactRat::zero()));
        assert_eq!(centre(&singleton), Some(ExactRat::new_reduced(1, 2)));
        assert!(fits(
            &singleton,
            ExactRat::new_reduced(1, 2),
            ExactRat::zero()
        ));

        let narrow = [ExactRat::new_reduced(1, 2), ExactRat::new_reduced(1, 1)];
        let quarter = ExactRat::new_reduced(1, 4);
        let three_quarters = ExactRat::new_reduced(3, 4);
        assert_eq!(radius(&narrow), Some(quarter));
        assert_eq!(centre(&narrow), Some(three_quarters));
        assert!(fits(&narrow, three_quarters, quarter));
        assert_eq!(
            extremes_uncovered(narrow[0], narrow[1], ExactRat::zero()),
            Some(true)
        );
        assert!(!rational_weight_in_census(3, 4));
        assert!(!rational_weight_in_census(1, 4));

        let wide = [ExactRat::new_reduced(-2, 1), ExactRat::new_reduced(2, 1)];
        let two = ExactRat::new_reduced(2, 1);
        assert_eq!(radius(&wide), Some(two));
        assert_eq!(centre(&wide), Some(ExactRat::zero()));
        assert!(fits(&wide, ExactRat::zero(), two));
        let three_halves = ExactRat::new_reduced(3, 2);
        assert!(three_halves < two);
        assert!(!rational_weight_in_census(3, 2));
        assert_eq!(
            extremes_uncovered(wide[0], wide[1], three_halves),
            Some(true)
        );
        assert_eq!(extremes_uncovered(wide[0], wide[1], two), Some(false));

        // One pair, not a census of every report family. The uniform budget
        // is the larger radius. The smaller radius does not fit the wider table.
        assert_eq!(largest_radius(&[&wide, &narrow]), Some(two));
        assert!(fits(&wide, centre(&wide).expect("wide centre"), two));
        assert!(fits(
            &narrow,
            centre(&narrow).expect("narrow centre"),
            two
        ));
        assert!(!fits(
            &wide,
            centre(&wide).expect("wide centre"),
            quarter
        ));
    }

    /// Length `4`, the unreduced spelling `2/2`, and numerator `3` are not
    /// rows. A budget outside the seven weights can still witness one blocked
    /// table; that witness is not a census of every budget.
    #[test]
    fn fibre_radius_outside_rows_are_not_counted() {
        assert!(rational_weight_in_census(-2, 1));
        assert!(rational_weight_in_census(1, 2));
        assert!(!rational_weight_in_census(2, 2));
        assert!(!rational_weight_in_census(-2, 2));
        assert!(!rational_weight_in_census(0, 2));
        assert!(!rational_weight_in_census(1, 3));
        assert!(!rational_weight_in_census(3, 1));
        assert!(!rational_weight_in_census(3, 2));

        let census = rational_census();
        assert_eq!(census.max_len, TABLE_LEN_MAX as u8);
        assert_eq!(census.tables, 400);
        assert!(census.tables < 1 + 7 + 49 + 343 + 2401);

        let longer = [
            ExactRat::zero(),
            ExactRat::zero(),
            ExactRat::zero(),
            ExactRat::zero(),
        ];
        assert_eq!(longer.len(), 4);
        assert!(!table_in_census(&longer));
        assert!(table_in_census(&[]));
        assert!(table_in_census(&[ExactRat::new_reduced(-1, 2)]));
    }
}
