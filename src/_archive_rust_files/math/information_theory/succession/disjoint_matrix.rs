//! DER-16213 (`DISJOINTMATRIX`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/DisjointMatrix.lean`.
//! The Lean file is not changed. `calibrated_scale` stays there.
//! This census does not range over every integer matrix and does not
//! range over every natural number. No floating value is formed.
//!
//! An entry is an integer in `-1, 0, 1`. A row count and a column count
//! are integers from `0` through `2`. A matrix is sparse when each row
//! has at most one nonzero entry. `apply` is the integer matrix-vector
//! product. Two vectors are disjoint when no coordinate is nonzero in
//! both. Preservation sends disjoint inputs to disjoint images.
//! Losslessness on the census vectors means equal images imply equal
//! inputs. The column condition is that every column has a nonzero entry.
//!
//! Task: on each matrix, preservation holds exactly when the matrix is
//! sparse. If it is not, the two standard basis vectors at the two
//! nonzero columns of that row are disjoint as inputs and their images
//! are not. If it is sparse, losslessness on the census vectors holds
//! exactly when every column is nonzero. For each fixed count from `0`
//! through `8`, `fixed * fixed` differs from `2 * (0 * 0 + 2 * 2)`.
//! Comparison class: row counts `0` through `2`, column counts `0`
//! through `2`, and entries in `-1, 0, 1`. There are `107` matrices.
//! The fixed counts are nine further rows. Cost measure: the entry slots
//! `rows * cols` of one matrix, at most `4`, and one product
//! `fixed * fixed` compared with `8`. A third row is not a row. A third
//! column is not a row. An entry of `2` is not a row. A fixed count of
//! `9` is not a row. The two checks do not claim every integer matrix
//! or every natural number.

/// Greatest row count and column count in the comparison class.
pub const DIM_MAX: usize = 2;

/// Shapes `(rows, cols)` with both counts from `0` through `2`.
pub const SHAPES: u32 = 9;

/// Matrices in the comparison class.
pub const ROWS: u32 = 107;

/// Matrices with at most one nonzero entry in each row.
pub const SPARSE_ROWS: u32 = 47;

/// Matrices with some row carrying two nonzero entries.
pub const NOT_SPARSE_ROWS: u32 = 60;

/// Sparse matrices in which every column has a nonzero entry.
pub const COLUMN_FULL_ROWS: u32 = 21;

/// Sparse matrices in which some column is zero.
pub const COLUMN_MISSING_ROWS: u32 = 26;

/// Sum of `rows * cols` over the comparison class.
pub const ENTRY_SLOTS: u32 = 363;

/// Greatest fixed count in the comparison class. The counts are `0` through `8`.
pub const FIXED_MAX: u32 = 8;

/// Fixed counts `0` through `8`.
pub const FIXED_ROWS: u32 = 9;

/// Census entries, in the order used by base-`3` codes: `0`, `1`, `-1`.
pub const ENTRY_DIGITS: [i32; 3] = [0, 1, -1];

/// The ordered-pair mixing matrix. Both rows have two nonzero entries.
pub const MIXING: [i32; 4] = [1, 1, 1, -1];

/// Sparse, and both columns are nonzero.
pub const SCALED_AXES: [i32; 4] = [1, 0, 0, -1];

/// Sparse, and the second column is zero.
pub const MISSING_COLUMN: [i32; 4] = [1, 0, -1, 0];

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub shapes: u32,
    pub rows: u32,
    pub sparse: u32,
    pub not_sparse: u32,
    pub preserve_agrees: u32,
    pub witness_holds: u32,
    pub column_exact: u32,
    pub column_full: u32,
    pub column_missing: u32,
    pub zero_column_witness: u32,
    pub entry_slots: u32,
    pub fixed_rows: u32,
    pub fixed_obstruct: u32,
}

/// `true` when `entry` is `-1`, `0`, or `1`.
pub fn entry_in_census(entry: i32) -> bool {
    ENTRY_DIGITS.contains(&entry)
}

/// `true` when both dimensions are `0` through `2` and every entry is in the census.
pub fn matrix_in_census(rows: usize, cols: usize, entries: &[i32]) -> bool {
    rows <= DIM_MAX
        && cols <= DIM_MAX
        && entries.len() == rows.saturating_mul(cols)
        && entries.iter().copied().all(entry_in_census)
}

/// `true` when `fixed` is `0` through `8`.
pub fn fixed_in_census(fixed: u32) -> bool {
    fixed <= FIXED_MAX
}

/// Lean's right-hand side `2 * (0 * 0 + 2 * 2)`.
pub fn pair_obstruction_target() -> u32 {
    2 * (0 * 0 + 2 * 2)
}

/// The checked obstruction on one fixed count. Overflow is not a census success.
pub fn fixed_square_differs(fixed: u32) -> bool {
    match fixed.checked_mul(fixed) {
        Some(square) => square != pair_obstruction_target(),
        None => false,
    }
}

/// The census matrix numbered `code` for this shape, or nothing outside the class.
pub fn matrix_from_code(rows: usize, cols: usize, code: u32) -> Option<Vec<i32>> {
    if rows > DIM_MAX || cols > DIM_MAX {
        return None;
    }
    let slots = rows.saturating_mul(cols) as u32;
    let count = 3u32.checked_pow(slots)?;
    if code >= count {
        return None;
    }
    let mut rest = code;
    let mut entries = Vec::with_capacity(rows.saturating_mul(cols));
    for _ in 0..rows.saturating_mul(cols) {
        let digit = rest % 3;
        rest /= 3;
        entries.push(ENTRY_DIGITS[digit as usize]);
    }
    Some(entries)
}

/// Every input whose coordinates lie in `-1, 0, 1`. A longer vector is not a row.
pub fn census_vectors(cols: usize) -> Vec<Vec<i32>> {
    if cols > DIM_MAX {
        return Vec::new();
    }
    let count = 3u32.pow(cols as u32);
    let mut vectors = Vec::with_capacity(count as usize);
    for code in 0..count {
        let mut rest = code;
        let mut vector = Vec::with_capacity(cols);
        for _ in 0..cols {
            let digit = rest % 3;
            rest /= 3;
            vector.push(ENTRY_DIGITS[digit as usize]);
        }
        vectors.push(vector);
    }
    vectors
}

/// Integer matrix-vector product. Nothing is returned when the shape or a product overflows.
pub fn apply(entries: &[i32], rows: usize, cols: usize, vector: &[i32]) -> Option<Vec<i32>> {
    if entries.len() != rows.saturating_mul(cols) || vector.len() != cols {
        return None;
    }
    let mut image = Vec::with_capacity(rows);
    for row in 0..rows {
        let mut sum = 0i32;
        for col in 0..cols {
            let term = entries[row * cols + col].checked_mul(vector[col])?;
            sum = sum.checked_add(term)?;
        }
        image.push(sum);
    }
    Some(image)
}

/// Lean `Disjoint` on a pair of equal length. No shared nonzero coordinate.
pub fn disjoint(left: &[i32], right: &[i32]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(left_entry, right_entry)| *left_entry == 0 || *right_entry == 0)
}

/// Lean `Sparse`: each row has at most one nonzero entry.
pub fn sparse(entries: &[i32], rows: usize, cols: usize) -> bool {
    if entries.len() != rows.saturating_mul(cols) {
        return false;
    }
    (0..rows).all(|row| {
        let mut nonzeros = 0u32;
        for col in 0..cols {
            if entries[row * cols + col] != 0 {
                nonzeros = nonzeros.saturating_add(1);
            }
        }
        nonzeros <= 1
    })
}

/// The first row with two nonzero columns, as `(row, left column, right column)`.
pub fn two_nonzero_columns(entries: &[i32], rows: usize, cols: usize) -> Option<(usize, usize, usize)> {
    if entries.len() != rows.saturating_mul(cols) {
        return None;
    }
    for row in 0..rows {
        let mut first: Option<usize> = None;
        for col in 0..cols {
            if entries[row * cols + col] != 0 {
                match first {
                    Some(left) => return Some((row, left, col)),
                    None => first = Some(col),
                }
            }
        }
    }
    None
}

fn basis(cols: usize, index: usize) -> Vec<i32> {
    let mut vector = vec![0i32; cols];
    if index < cols {
        vector[index] = 1;
    }
    vector
}

/// The two standard basis vectors at a non-sparse row are disjoint, and their images are not.
pub fn basis_witness_splits(entries: &[i32], rows: usize, cols: usize) -> bool {
    let Some((_, left, right)) = two_nonzero_columns(entries, rows, cols) else {
        return false;
    };
    let left_basis = basis(cols, left);
    let right_basis = basis(cols, right);
    if !disjoint(&left_basis, &right_basis) {
        return false;
    }
    let Some(left_image) = apply(entries, rows, cols, &left_basis) else {
        return false;
    };
    let Some(right_image) = apply(entries, rows, cols, &right_basis) else {
        return false;
    };
    !disjoint(&left_image, &right_image)
}

/// Every column has a nonzero entry. Zero columns make this false. No columns makes it true.
pub fn columns_nonzero(entries: &[i32], rows: usize, cols: usize) -> bool {
    if entries.len() != rows.saturating_mul(cols) {
        return false;
    }
    (0..cols).all(|col| (0..rows).any(|row| entries[row * cols + col] != 0))
}

/// A zero column sends its basis vector and the zero vector to the same image.
pub fn zero_column_collides(entries: &[i32], rows: usize, cols: usize) -> bool {
    if entries.len() != rows.saturating_mul(cols) {
        return false;
    }
    let Some(col) = (0..cols).find(|col| (0..rows).all(|row| entries[row * cols + *col] == 0)) else {
        return false;
    };
    let spike = basis(cols, col);
    let zeros = vec![0i32; cols];
    let Some(spike_image) = apply(entries, rows, cols, &spike) else {
        return false;
    };
    let Some(zero_image) = apply(entries, rows, cols, &zeros) else {
        return false;
    };
    spike_image == zero_image && spike != zeros
}

/// Preservation on one finite list of inputs.
pub fn preserves_on_vectors(entries: &[i32], rows: usize, cols: usize, vectors: &[Vec<i32>]) -> bool {
    for left in vectors {
        for right in vectors {
            if !disjoint(left, right) {
                continue;
            }
            let Some(left_image) = apply(entries, rows, cols, left) else {
                return false;
            };
            let Some(right_image) = apply(entries, rows, cols, right) else {
                return false;
            };
            if !disjoint(&left_image, &right_image) {
                return false;
            }
        }
    }
    true
}

/// Losslessness on one finite list of inputs.
pub fn lossless_on_vectors(entries: &[i32], rows: usize, cols: usize, vectors: &[Vec<i32>]) -> bool {
    for left in vectors {
        for right in vectors {
            let Some(left_image) = apply(entries, rows, cols, left) else {
                return false;
            };
            let Some(right_image) = apply(entries, rows, cols, right) else {
                return false;
            };
            if left_image == right_image && left != right {
                return false;
            }
        }
    }
    true
}

/// One pass over the comparison class.
pub fn disjoint_matrix_census() -> Census {
    let vectors = [census_vectors(0), census_vectors(1), census_vectors(2)];
    let mut census = Census {
        shapes: 0,
        rows: 0,
        sparse: 0,
        not_sparse: 0,
        preserve_agrees: 0,
        witness_holds: 0,
        column_exact: 0,
        column_full: 0,
        column_missing: 0,
        zero_column_witness: 0,
        entry_slots: 0,
        fixed_rows: 0,
        fixed_obstruct: 0,
    };
    for rows in 0..=DIM_MAX {
        for cols in 0..=DIM_MAX {
            census.shapes = census.shapes.saturating_add(1);
            let slots = (rows * cols) as u32;
            let Some(count) = 3u32.checked_pow(slots) else {
                continue;
            };
            for code in 0..count {
                let Some(entries) = matrix_from_code(rows, cols, code) else {
                    continue;
                };
                if !matrix_in_census(rows, cols, &entries) {
                    continue;
                }
                census.rows = census.rows.saturating_add(1);
                census.entry_slots = census.entry_slots.saturating_add(slots);
                let is_sparse = sparse(&entries, rows, cols);
                let preserves = preserves_on_vectors(&entries, rows, cols, &vectors[cols]);
                if is_sparse == preserves {
                    census.preserve_agrees = census.preserve_agrees.saturating_add(1);
                }
                if is_sparse {
                    census.sparse = census.sparse.saturating_add(1);
                    let full = columns_nonzero(&entries, rows, cols);
                    let lossless = lossless_on_vectors(&entries, rows, cols, &vectors[cols]);
                    if full == lossless {
                        census.column_exact = census.column_exact.saturating_add(1);
                    }
                    if full {
                        census.column_full = census.column_full.saturating_add(1);
                    } else {
                        census.column_missing = census.column_missing.saturating_add(1);
                        if zero_column_collides(&entries, rows, cols) {
                            census.zero_column_witness = census.zero_column_witness.saturating_add(1);
                        }
                    }
                } else {
                    census.not_sparse = census.not_sparse.saturating_add(1);
                    if basis_witness_splits(&entries, rows, cols) {
                        census.witness_holds = census.witness_holds.saturating_add(1);
                    }
                }
            }
        }
    }
    for fixed in 0..=FIXED_MAX {
        if !fixed_in_census(fixed) {
            continue;
        }
        census.fixed_rows = census.fixed_rows.saturating_add(1);
        if fixed_square_differs(fixed) {
            census.fixed_obstruct = census.fixed_obstruct.saturating_add(1);
        }
    }
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    fn closed_form() -> (u32, u32, u32, u32) {
        let mut total = 0u32;
        let mut sparse_count = 0u32;
        let mut full = 0u32;
        let mut slots = 0u32;
        for rows in 0u32..=DIM_MAX as u32 {
            for cols in 0u32..=DIM_MAX as u32 {
                let matrices = 3u32.checked_pow(rows * cols).expect("shape in range");
                let sparse_matrices = (1 + 2 * cols).checked_pow(rows).expect("shape in range");
                total = total.saturating_add(matrices);
                sparse_count = sparse_count.saturating_add(sparse_matrices);
                slots = slots.saturating_add(matrices.saturating_mul(rows.saturating_mul(cols)));
                let column_full = if cols == 0 {
                    1
                } else if cols == 1 {
                    matrices - 1
                } else {
                    let supported = 5u32.checked_pow(rows).expect("shape in range");
                    let one_column = 3u32.checked_pow(rows).expect("shape in range");
                    supported + 1 - 2 * one_column
                };
                full = full.saturating_add(column_full);
            }
        }
        (total, sparse_count, full, slots)
    }

    #[test]
    fn disjoint_matrix_census_counts() {
        assert_eq!(ENTRY_DIGITS, [0, 1, -1]);
        assert_eq!(pair_obstruction_target(), 8);
        assert_eq!(census_vectors(0).len(), 1);
        assert_eq!(census_vectors(1).len(), 3);
        assert_eq!(census_vectors(2).len(), 9);
        assert!(census_vectors(3).is_empty());
        let (total, sparse_count, full, slots) = closed_form();
        assert_eq!(total, ROWS);
        assert_eq!(sparse_count, SPARSE_ROWS);
        assert_eq!(total - sparse_count, NOT_SPARSE_ROWS);
        assert_eq!(full, COLUMN_FULL_ROWS);
        assert_eq!(sparse_count - full, COLUMN_MISSING_ROWS);
        assert_eq!(slots, ENTRY_SLOTS);

        let census = disjoint_matrix_census();
        assert_eq!(census.shapes, SHAPES);
        assert_eq!(census.rows, ROWS);
        assert_eq!(census.sparse, SPARSE_ROWS);
        assert_eq!(census.not_sparse, NOT_SPARSE_ROWS);
        assert_eq!(census.sparse + census.not_sparse, census.rows);
        assert_eq!(census.preserve_agrees, ROWS);
        assert_eq!(census.witness_holds, NOT_SPARSE_ROWS);
        assert_eq!(census.column_exact, SPARSE_ROWS);
        assert_eq!(census.column_full, COLUMN_FULL_ROWS);
        assert_eq!(census.column_missing, COLUMN_MISSING_ROWS);
        assert_eq!(census.column_full + census.column_missing, census.sparse);
        assert_eq!(census.zero_column_witness, COLUMN_MISSING_ROWS);
        assert_eq!(census.entry_slots, ENTRY_SLOTS);
        assert_eq!(census.fixed_rows, FIXED_ROWS);
        assert_eq!(census.fixed_obstruct, FIXED_ROWS);

        let vectors = census_vectors(2);
        assert!(!sparse(&MIXING, 2, 2));
        assert!(basis_witness_splits(&MIXING, 2, 2));
        assert!(!preserves_on_vectors(&MIXING, 2, 2, &vectors));
        let left = apply(&MIXING, 2, 2, &[1, 0]).expect("mixing column");
        let right = apply(&MIXING, 2, 2, &[0, 1]).expect("mixing column");
        assert_eq!(left, vec![1, 1]);
        assert_eq!(right, vec![1, -1]);
        assert!(disjoint(&[1, 0], &[0, 1]));
        assert!(!disjoint(&left, &right));

        assert!(sparse(&SCALED_AXES, 2, 2));
        assert!(columns_nonzero(&SCALED_AXES, 2, 2));
        assert!(preserves_on_vectors(&SCALED_AXES, 2, 2, &vectors));
        assert!(lossless_on_vectors(&SCALED_AXES, 2, 2, &vectors));
        assert_eq!(apply(&SCALED_AXES, 2, 2, &[1, -1]).expect("axes"), vec![1, 1]);

        assert!(sparse(&MISSING_COLUMN, 2, 2));
        assert!(!columns_nonzero(&MISSING_COLUMN, 2, 2));
        assert!(zero_column_collides(&MISSING_COLUMN, 2, 2));
        assert!(!lossless_on_vectors(&MISSING_COLUMN, 2, 2, &vectors));
        assert!(preserves_on_vectors(&MISSING_COLUMN, 2, 2, &vectors));
    }

    /// A third row, a third column, an entry of `2`, and a fixed count of `9` are not rows.
    #[test]
    fn disjoint_matrix_outside_rows_are_not_counted() {
        assert!(!matrix_in_census(3, 1, &[0, 0, 0]));
        assert!(!matrix_in_census(1, 3, &[0, 0, 0]));
        assert!(!matrix_in_census(1, 1, &[2]));
        assert!(!matrix_in_census(2, 2, &[1, 1, 1, 2]));
        assert!(matrix_from_code(3, 0, 0).is_none());
        assert!(matrix_from_code(2, 2, 81).is_none());
        assert!(matrix_in_census(2, 2, &MIXING));
        assert!(!fixed_in_census(9));
        assert!(fixed_square_differs(9));
        assert_eq!(9u32.checked_mul(9), Some(81));
    }
}
