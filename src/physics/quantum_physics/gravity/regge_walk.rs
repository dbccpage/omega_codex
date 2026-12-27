//! Return transport on a triangle and Regge deficits on regular simplex stars.
//! The integer cochain, sign transport, and edge metric are separately supplied.

#[path = "regge_walk/metric_return.rs"]
pub mod metric_return;

use omega_general_relativity::dihedral_angles::{
    pentachoron_dihedral_angle_at_triangle, tetrahedron_dihedral_angle_at_edge, triangle_angle_at,
};
use engine_holonomy::{
    error::HolonomyError, gauge_fixing::flat_cyclic_gauge_classes, graph::CellComplex,
};
use num_bigint::BigUint;
use std::f64::consts::TAU;

/// Oriented edges are 01, 12, 20. Subtracting the gradient of (0, a, a+b)
/// clears the first two. The signed sum bounds every representative's L1 norm.
pub fn tree_reduce_integer(edges: [i64; 3]) -> [i128; 3] {
    let [a, b, c] = edges.map(i128::from);
    let potential = [0, a, a + b];
    [
        a - (potential[1] - potential[0]),
        b - (potential[2] - potential[1]),
        c - (potential[0] - potential[2]),
    ]
}

/// A true edge reverses the transported sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignTriangle(pub [bool; 3]);

impl SignTriangle {
    pub fn change_frames(self, vertex_flips: [bool; 3]) -> Self {
        Self(std::array::from_fn(|i| {
            vertex_flips[i] ^ self.0[i] ^ vertex_flips[(i + 1) % 3]
        }))
    }

    pub fn tree_gauge(self) -> Self {
        let [a, b, _] = self.0;
        self.change_frames([false, a, a ^ b])
    }

    pub fn return_sign(self, initial_negative: bool) -> bool {
        self.0
            .into_iter()
            .fold(initial_negative, |sign, edge| sign ^ edge)
    }
}

/// Count flat sign connections modulo changes of vertex frames before and after
/// attaching the cycle as a face, using the same oriented edges both times.
pub fn flat_sign_classes() -> Result<[BigUint; 2], HolonomyError> {
    let mut triangle = CellComplex::new(Default::default());
    let vertices = ["0", "1", "2"].map(str::to_owned);
    for vertex in &vertices {
        triangle.add_vertex(vertex)?;
    }
    for i in 0..3 {
        triangle.add_edge(&vertices[i], &vertices[(i + 1) % 3])?;
    }
    let hollow = flat_cyclic_gauge_classes(&triangle, 2)?;
    triangle.add_face("012", &vertices)?;
    Ok([hollow, flat_cyclic_gauge_classes(&triangle, 2)?])
}

/// Local contributions about a vertex in 2D, an edge in 3D and a triangle in 4D.
#[derive(Debug)]
pub struct RegularHinges {
    pub deficits: [f64; 3],
    pub triangle_area: f64,
    pub triangle_action: f64,
}

/// Each star is its central hinge joined to a ring of k vertices. Successive
/// vertices of that ring complete one incident simplex, including the wraparound.
/// Angles are scale invariant, so evaluate them in units of the common edge.
pub fn regular_hinges(valence: u8, edge_length: f64) -> Result<RegularHinges, String> {
    let k = usize::from(valence);
    if k < 3 {
        return Err("a simple ring needs at least three vertices".into());
    }
    if !edge_length.is_finite() || edge_length <= 0.0 {
        return Err("the regular metric needs a finite positive edge length".into());
    }
    let unit = |a, b| (a != b).then_some(1.0);
    let mut angles = [0.0; 3];
    for i in 0..k {
        let next = (i + 1) % k;
        angles[0] += triangle_angle_at(&[0, 1 + i, 1 + next], 0, unit)?;
        angles[1] += tetrahedron_dihedral_angle_at_edge(&[0, 1, 2 + i, 2 + next], (0, 1), unit)?;
        angles[2] +=
            pentachoron_dihedral_angle_at_triangle(&[0, 1, 2, 3 + i, 3 + next], &[0, 1, 2], unit)?;
    }
    let deficits = angles.map(|sum| TAU - sum);
    let triangle_area = (3.0_f64.sqrt() / 4.0 * edge_length) * edge_length;
    let triangle_action = triangle_area * deficits[2];
    if !triangle_area.is_finite()
        || triangle_area == 0.0
        || !triangle_action.is_finite()
        || (triangle_action == 0.0 && deficits[2] != 0.0)
    {
        return Err("the hinge measure or action is outside the numeric range".into());
    }
    Ok(RegularHinges {
        deficits,
        triangle_area,
        triangle_action,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(n: u8) -> [bool; 3] {
        std::array::from_fn(|i| n & (1 << i) != 0)
    }

    #[test]
    fn every_vertex_gauge_preserves_the_two_return_classes() {
        let mut sizes = [0; 2];
        for edges in 0..8 {
            let triangle = SignTriangle(bits(edges));
            let once = triangle.return_sign(false);
            sizes[usize::from(once)] += 1;
            assert_eq!(triangle.tree_gauge(), SignTriangle([false, false, once]));
            assert!(!triangle.return_sign(once));
            for gauge in 0..8 {
                let transformed = triangle.change_frames(bits(gauge));
                assert_eq!(transformed.tree_gauge(), triangle.tree_gauge());
                assert_eq!(transformed.return_sign(true), !once);
            }
        }
        assert_eq!(sizes, [4, 4]);
        assert_eq!(flat_sign_classes().unwrap(), [2u8.into(), 1u8.into()]);
    }

    #[test]
    fn integer_tree_reduction_attains_the_lower_bound() {
        for a in -2..=2 {
            for b in -2..=2 {
                for c in -2..=2 {
                    let reduced = tree_reduce_integer([a, b, c]);
                    assert_eq!(reduced, [0, 0, i128::from(a + b + c)]);
                    for x in -2..=2 {
                        for y in -2..=2 {
                            let shifted = [a - x, b - (y - x), c + y];
                            assert_eq!(tree_reduce_integer(shifted), reduced);
                            assert!(shifted.map(i64::abs).iter().sum::<i64>() >= (a + b + c).abs());
                        }
                    }
                }
            }
        }
        assert_eq!(
            tree_reduce_integer([i64::MAX; 3])[2],
            3 * i128::from(i64::MAX)
        );
    }

    #[test]
    fn deficits_from_incident_simplices_and_area_scaling() {
        for k in [3, 5, 6, 7] {
            let unit = regular_hinges(k, 1.0).unwrap();
            for (got, cos) in unit.deficits.into_iter().zip([0.5_f64, 1.0 / 3.0, 0.25]) {
                assert!((got - (TAU - f64::from(k) * cos.acos())).abs() < 1e-12);
            }
            let scaled = regular_hinges(k, 2.0).unwrap();
            assert_eq!(scaled.deficits, unit.deficits);
            assert!((scaled.triangle_area - 3.0_f64.sqrt()).abs() < 1e-14);
            assert_eq!(scaled.triangle_action, 4.0 * unit.triangle_action);
        }
        assert!(regular_hinges(2, 1.0).is_err());
        for length in [
            0.0,
            -1.0,
            f64::NAN,
            f64::INFINITY,
            f64::MAX,
            f64::MIN_POSITIVE,
            3.3e-162,
        ] {
            assert!(regular_hinges(5, length).is_err());
        }
    }
}
