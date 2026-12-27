//! Column-by-column Gaussian elimination over `BigRational`.
//!
//! AuthorityEffect: None.

use crate::error::AlephError;
use crate::exact_rational::BigRational;

pub fn determinant<const N: usize>(
    matrix: &[[BigRational; N]; N],
) -> Result<BigRational, AlephError> {
    if N == 0 {
        return Ok(BigRational::one());
    }
    let mut rows = matrix.clone();
    let mut sign = BigRational::one();
    for column in 0..N {
        let pivot_row = pivot_row(&rows, column);
        if rows[pivot_row][column].is_zero() {
            return Ok(BigRational::zero());
        }
        if pivot_row != column {
            rows.swap(column, pivot_row);
            sign = -sign;
        }
        eliminate_below(&mut rows, None, column)?;
    }
    let mut det = sign;
    for (index, row) in rows.iter().enumerate() {
        det *= &row[index];
    }
    Ok(det)
}

pub fn solve<const N: usize>(
    matrix: &[[BigRational; N]; N],
    rhs: &[BigRational; N],
) -> Result<[BigRational; N], AlephError> {
    if N == 0 {
        return Ok(std::array::from_fn(|_| BigRational::zero()));
    }
    let mut rows = matrix.clone();
    let mut values = rhs.clone();
    for column in 0..N {
        let pivot_row = pivot_row(&rows, column);
        if rows[pivot_row][column].is_zero() {
            return Err(AlephError::InvalidGeometry(
                "singular matrix encountered during exact solve".to_string(),
            ));
        }
        if pivot_row != column {
            rows.swap(column, pivot_row);
            values.swap(column, pivot_row);
        }
        eliminate_below(&mut rows, Some(&mut values), column)?;
    }
    back_substitute(&rows, &values)
}

fn pivot_row<const N: usize>(rows: &[[BigRational; N]; N], column: usize) -> usize {
    let mut chosen = column;
    let mut best = rows[column][column].abs();
    for (row, entries) in rows.iter().enumerate().skip(column + 1) {
        let magnitude = entries[column].abs();
        if magnitude > best {
            best = magnitude;
            chosen = row;
        }
    }
    chosen
}

fn eliminate_below<const N: usize>(
    rows: &mut [[BigRational; N]; N],
    mut rhs: Option<&mut [BigRational; N]>,
    column: usize,
) -> Result<(), AlephError> {
    let pivot = rows[column][column].clone();
    for row in (column + 1)..N {
        let factor = rows[row][column].checked_div(&pivot)?;
        rows[row][column] = BigRational::zero();
        let pivot_tail = rows[column].clone();
        for later_cell in rows[row].iter_mut().take(N).skip(column + 1).zip(pivot_tail.iter().skip(column + 1)) {
            let (dst, src) = later_cell;
            let product = &factor * src;
            *dst = &*dst - &product;
        }
        if let Some(values) = rhs.as_mut() {
            let product = &factor * &values[column];
            values[row] = &values[row] - &product;
        }
    }
    Ok(())
}

fn back_substitute<const N: usize>(
    rows: &[[BigRational; N]; N],
    values: &[BigRational; N],
) -> Result<[BigRational; N], AlephError> {
    let mut solution = std::array::from_fn(|_| BigRational::zero());
    for row in (0..N).rev() {
        if rows[row][row].is_zero() {
            return Err(AlephError::InvalidGeometry(
                "singular matrix during back substitution".to_string(),
            ));
        }
        let mut sum = values[row].clone();
        for column in (row + 1)..N {
            let prod = &rows[row][column] * &solution[column];
            sum = &sum - &prod;
        }
        solution[row] = sum.checked_div(&rows[row][row])?;
    }
    Ok(solution)
}
