//! Cayley-Menger determinants and the rational signed 4-volume.
//!
//! AuthorityEffect: None.

use super::gaussian;
use super::q_i64;
use crate::error::AlephError;
use crate::exact_rational::BigRational;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CayleyMengerResult {
    pub dimension: u8,
    pub determinant: BigRational,
    pub volume_squared: BigRational,
}

pub fn cayley_menger(
    dimension: u8,
    squared_lengths: &[[BigRational; 5]; 5],
) -> Result<CayleyMengerResult, AlephError> {
    if !(1..=4).contains(&dimension) {
        return Err(AlephError::OutOfRange {
            field: "dimension".to_string(),
            detail: format!("expected 1..=4, got {dimension}"),
        });
    }
    let last = usize::from(dimension);
    let vertices = last + 1;
    for (i, row) in squared_lengths.iter().enumerate().take(vertices) {
        if !row[i].is_zero() {
            return Err(AlephError::InvalidGeometry(
                "diagonal squared edge length must be zero".to_string(),
            ));
        }
        for (j, cell) in row.iter().enumerate().take(vertices) {
            if cell != &squared_lengths[j][i] {
                return Err(AlephError::InvalidGeometry(
                    "squared edge length matrix must be symmetric".to_string(),
                ));
            }
        }
    }
    let determinant = match dimension {
        1 => bordered_det::<3>(squared_lengths, vertices)?,
        2 => bordered_det::<4>(squared_lengths, vertices)?,
        3 => bordered_det::<5>(squared_lengths, vertices)?,
        4 => bordered_det::<6>(squared_lengths, vertices)?,
        other => {
            return Err(AlephError::OutOfRange {
                field: "dimension".to_string(),
                detail: format!("expected 1..=4, got {other}"),
            })
        }
    };
    let volume_squared = volume_squared_from_det(dimension, &determinant)?;
    Ok(CayleyMengerResult {
        dimension,
        determinant,
        volume_squared,
    })
}

/// `det(v1-v0 | v2-v0 | v3-v0 | v4-v0) / 24`.
pub fn signed_volume_4(verts: &[[BigRational; 4]; 5]) -> Result<BigRational, AlephError> {
    let mut columns: [[BigRational; 4]; 4] =
        std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for column in 0..4 {
        for (row, col_arr) in columns.iter_mut().enumerate() {
            col_arr[column] = &verts[column + 1][row] - &verts[0][row];
        }
    }
    let det = gaussian::determinant(&columns)?;
    det.checked_div(&q_i64(24))
}

fn bordered_det<const N: usize>(
    squared_lengths: &[[BigRational; 5]; 5],
    dimension: usize,
) -> Result<BigRational, AlephError> {
    let mut bordered: [[BigRational; N]; N] =
        std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for (index, brow) in bordered.iter_mut().enumerate().take(N).skip(1) {
        brow[0] = BigRational::one();
        let _ = index;
    }
    for cell in bordered[0].iter_mut().take(N).skip(1) {
        *cell = BigRational::one();
    }
    for row in 0..dimension {
        for column in 0..dimension {
            bordered[row + 1][column + 1] = squared_lengths[row][column].clone();
        }
    }
    gaussian::determinant(&bordered)
}

fn volume_squared_from_det(
    dimension: u8,
    determinant: &BigRational,
) -> Result<BigRational, AlephError> {
    let mut factorial = BigRational::one();
    for value in 1..=i64::from(dimension) {
        factorial *= q_i64(value);
    }
    let mut two_power = BigRational::one();
    let two = q_i64(2);
    for _ in 0..dimension {
        two_power *= &two;
    }
    let denominator = &(&two_power * &factorial) * &factorial;
    if denominator.is_zero() {
        return Err(AlephError::DivisionByZero(
            "Cayley-Menger volume denominator cannot be zero".to_string(),
        ));
    }
    let signed = if dimension.is_multiple_of(2) {
        -determinant
    } else {
        determinant.clone()
    };
    signed.checked_div(&denominator)
}
