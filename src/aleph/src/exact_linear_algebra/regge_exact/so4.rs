//! Matrices in `SO(4, Q)`: `M^T M = I` and `det M = 1`, checked entrywise over `Q`.
//!
//! AuthorityEffect: None.

use super::bivector::Bivector4;
use super::gaussian;
use crate::error::AlephError;
use crate::exact_rational::BigRational;

const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct So4 {
    pub m: [[BigRational; 4]; 4],
}

impl So4 {
    pub fn identity() -> Self {
        let mut m = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
        for (index, row) in m.iter_mut().enumerate() {
            row[index] = BigRational::one();
        }
        Self { m }
    }

    pub fn try_new(m: [[BigRational; 4]; 4]) -> Result<Self, AlephError> {
        for column in 0..4 {
            for row in 0..4 {
                let mut gram = BigRational::zero();
                for k_row in &m {
                    gram += &k_row[column] * &k_row[row];
                }
                let expected = if column == row {
                    BigRational::one()
                } else {
                    BigRational::zero()
                };
                if gram != expected {
                    return Err(AlephError::InvalidGeometry(
                        "matrix is not orthogonal over Q".to_string(),
                    ));
                }
            }
        }
        let det = gaussian::determinant(&m)?;
        if det != BigRational::one() {
            return Err(AlephError::InvalidGeometry(
                "matrix determinant is not 1 over Q".to_string(),
            ));
        }
        Ok(Self { m })
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut m = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
        for (row, out_row) in m.iter_mut().enumerate() {
            for (column, cell) in out_row.iter_mut().enumerate() {
                let mut sum = BigRational::zero();
                for k in 0..4 {
                    sum += &self.m[row][k] * &other.m[k][column];
                }
                *cell = sum;
            }
        }
        Self { m }
    }

    pub fn transpose(&self) -> Self {
        let mut m = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
        for (row, out_row) in m.iter_mut().enumerate() {
            for (column, cell) in out_row.iter_mut().enumerate() {
                *cell = self.m[column][row].clone();
            }
        }
        Self { m }
    }

    pub fn act_vector(&self, v: &[BigRational; 4]) -> [BigRational; 4] {
        std::array::from_fn(|row| {
            let mut sum = BigRational::zero();
            for (m_cell, v_cell) in self.m[row].iter().zip(v.iter()) {
                sum += m_cell * v_cell;
            }
            sum
        })
    }

    pub fn act_bivector(&self, bivector: &Bivector4) -> Bivector4 {
        let mut image = [
            BigRational::zero(),
            BigRational::zero(),
            BigRational::zero(),
            BigRational::zero(),
            BigRational::zero(),
            BigRational::zero(),
        ];
        for (out_index, (a, b)) in PAIRS.iter().copied().enumerate() {
            let mut sum = BigRational::zero();
            for (in_index, (i, j)) in PAIRS.iter().copied().enumerate() {
                let coefficient =
                    &self.m[a][i] * &self.m[b][j] - &self.m[b][i] * &self.m[a][j];
                sum += &bivector.c[in_index] * &coefficient;
            }
            image[out_index] = sum;
        }
        Bivector4::from_components(image)
    }

    pub fn frobenius_defect_squared(&self) -> BigRational {
        let mut sum = BigRational::zero();
        for row in 0..4 {
            for column in 0..4 {
                let delta = if row == column {
                    BigRational::one()
                } else {
                    BigRational::zero()
                };
                let diff = &self.m[row][column] - delta;
                sum += &diff * &diff;
            }
        }
        sum
    }

    pub fn is_identity(&self) -> bool {
        self.m.iter().enumerate().all(|(row, entries)| {
            entries.iter().enumerate().all(|(column, entry)| {
                let expected = if row == column {
                    BigRational::one()
                } else {
                    BigRational::zero()
                };
                entry == &expected
            })
        })
    }
}
