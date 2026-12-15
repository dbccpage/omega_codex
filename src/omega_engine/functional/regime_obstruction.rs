//! Exact aggregation for the legacy regime retraction diagnostic.
//!
//! Boundary mass is half the L1 endpoint imbalance per face; curvature is
//! the L1 distance of each ordered loop product from identity. A failing
//! obligation has a floor of one. These are declared regime penalties, not
//! a claim that arbitrary homology and holonomy inputs share one quotient.
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

type OrientedEdge = (i64, i64, i64);

/// Add native functional receipts and the declared topological penalties.
pub fn aggregate(
    boundary_faces: &[Vec<Vec<OrientedEdge>>],
    loop_products: &[Vec<Vec<BigRational>>],
    boundary_failures: usize,
    components: &[(BigRational, BigRational)],
) -> Result<(BigRational, BigRational), &'static str> {
    let mut phi1 = BigRational::from_integer(boundary_failures.into());
    let mut gamma2 = BigRational::zero();
    for faces in boundary_faces {
        let mut mass = BigRational::zero();
        for face in faces {
            let mut net = BTreeMap::new();
            for (tail, head, sign) in face {
                *net.entry(*head).or_insert_with(num_bigint::BigInt::zero) += *sign;
                *net.entry(*tail).or_insert_with(num_bigint::BigInt::zero) -= *sign;
            }
            let norm: num_bigint::BigInt = net.values().map(Signed::abs).sum();
            mass += BigRational::new(norm, 2.into());
        }
        if !mass.is_zero() {
            phi1 += mass.max(BigRational::one());
        }
    }
    for product in loop_products {
        let dimension = product.len();
        if product.iter().any(|row| row.len() != dimension) {
            return Err("loop product must be square");
        }
        let mut mass = BigRational::zero();
        for (i, row) in product.iter().enumerate() {
            for (j, value) in row.iter().enumerate() {
                let identity = if i == j {
                    BigRational::one()
                } else {
                    BigRational::zero()
                };
                mass += (value - identity).abs();
            }
        }
        if !mass.is_zero() {
            gamma2 += mass.max(BigRational::one());
        }
    }
    for (boundary, closure) in components {
        if boundary.is_negative() || closure.is_negative() {
            return Err("negative functional component");
        }
        phi1 += boundary;
        gamma2 += closure;
    }
    Ok((phi1, gamma2))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_closed_and_rational_components_are_distinguished() {
        let open = vec![vec![(0, 1, 1), (1, 2, 1)]];
        let closed = vec![vec![(0, 1, 1), (1, 2, 1), (2, 0, 1)]];
        let half = BigRational::new(1.into(), 2.into());
        let swap = vec![
            vec![BigRational::zero(), BigRational::one()],
            vec![BigRational::one(), BigRational::zero()],
        ];
        assert_eq!(
            aggregate(&[open, closed], &[swap], 1, &[(half.clone(), half.clone())]),
            Ok((
                BigRational::new(5.into(), 2.into()),
                BigRational::new(9.into(), 2.into())
            ))
        );
        assert_eq!(
            aggregate(&[], &[], 0, &[]),
            Ok((BigRational::zero(), BigRational::zero()))
        );
        assert!(aggregate(&[], &[], 0, &[(-half, BigRational::zero())]).is_err());
        assert!(aggregate(&[], &[vec![vec![]]], 0, &[]).is_err());
    }
}
