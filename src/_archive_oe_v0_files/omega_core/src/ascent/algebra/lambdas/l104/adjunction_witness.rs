//! L104 — Adjunction Witness (M004)
//!
//! An adjunction F ⊣ G consists of:
//! - Functors F: C → D, G: D → C
//! - Natural transformations η: Id_C → GF (unit), ε: FG → Id_D (counit)
//!
//! satisfying the **triangle identities**:
//!
//! ```text
//! ε_{F(A)} ∘ F(η_A) = id_{F(A)}     (first triangle)
//! G(ε_B)  ∘ η_{G(B)} = id_{G(B)}     (second triangle)
//! ```
//!
//! These ensure the unit and counit are "inverse enough" to witness the adjunction.

use serde::{Deserialize, Serialize};

/// Data for verifying an adjunction at a specific object.
#[derive(Debug, Clone)]
pub struct AdjunctionDataPoint {
    /// Object label (for reporting).
    pub label: String,
    /// η_A: unit at object A (scalar or matrix trace).
    pub unit: f64,
    /// ε_{F(A)}: counit at F(A).
    pub counit_at_fa: f64,
    /// F(η_A): functor F applied to the unit.
    pub f_of_unit: f64,
    /// G(ε_B): functor G applied to the counit.
    pub g_of_counit: f64,
    /// η_{G(B)}: unit at G(B).
    pub unit_at_gb: f64,
}

/// Result of adjunction verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AdjunctionVerdict {
    /// First triangle identity holds for all objects?
    pub first_triangle_ok: bool,
    /// Second triangle identity holds for all objects?
    pub second_triangle_ok: bool,
    /// Both triangle identities hold?
    pub is_adjunction: bool,
    /// Maximum defect across all checks.
    pub max_defect: f64,
    /// Number of objects checked.
    pub objects_checked: usize,
    /// Individual defects: (first_triangle_defect, second_triangle_defect) per object.
    pub defects: Vec<(f64, f64)>,
}

/// Verify triangle identities for an adjunction.
///
/// For each object:
///   First triangle:  |ε_{F(A)} ∘ F(η_A) - 1| < ε
///   Second triangle: |G(ε_B) ∘ η_{G(B)} - 1| < ε
///
/// In scalar form: ε·F(η) = 1 and G(ε)·η = 1.
pub fn verify_triangle_identities(
    data: &[AdjunctionDataPoint],
    tolerance: f64,
) -> AdjunctionVerdict {
    let mut first_ok = true;
    let mut second_ok = true;
    let mut max_defect = 0.0f64;
    let mut defects = Vec::with_capacity(data.len());

    for d in data {
        // First triangle: ε_{F(A)} ∘ F(η_A) = id_{F(A)}
        // Scalar: counit_at_fa * f_of_unit should equal 1.0
        let first_value = d.counit_at_fa * d.f_of_unit;
        let first_defect = (first_value - 1.0).abs();

        // Second triangle: G(ε_B) ∘ η_{G(B)} = id_{G(B)}
        // Scalar: g_of_counit * unit_at_gb should equal 1.0
        let second_value = d.g_of_counit * d.unit_at_gb;
        let second_defect = (second_value - 1.0).abs();

        let defect = first_defect.max(second_defect);
        max_defect = max_defect.max(defect);
        defects.push((first_defect, second_defect));

        if first_defect > tolerance {
            first_ok = false;
        }
        if second_defect > tolerance {
            second_ok = false;
        }
    }

    AdjunctionVerdict {
        first_triangle_ok: first_ok,
        second_triangle_ok: second_ok,
        is_adjunction: first_ok && second_ok,
        max_defect,
        objects_checked: data.len(),
        defects,
    }
}

/// Convenience: verify a free-forgetful style adjunction where
/// unit η maps x → [x] (inclusion into free structure)
/// and counit ε evaluates the free structure.
///
/// For the free monoid adjunction: η(a) = "a", ε([a,b,c]) = a·b·c.
/// The triangle identities become:
///   ε(F(η(a))) = ε(F("a")) = ε(["a"]) = "a" → identity ✓
///   G(ε(M)) ∘ η(G(M)) → identity ✓
pub fn verify_free_forgetful_adjunction(
    unit_values: &[f64],
    counit_values: &[f64],
    tolerance: f64,
) -> AdjunctionVerdict {
    // For a free-forgetful adjunction with scalar proxy:
    // η(a) = a (inclusion, value = a)
    // ε(F(a)) = a (evaluation, value = a)
    // F(η(a)) = η(a) = a (free functor is identity on morphisms of this form)
    // Triangle: ε · F(η) = 1
    let data: Vec<AdjunctionDataPoint> = unit_values
        .iter()
        .zip(counit_values.iter())
        .enumerate()
        .map(|(i, (&u, &c))| {
            // For free-forgetful: if η(a) = a and ε inverts,
            // then c * u = 1, i.e., ε = 1/η.
            AdjunctionDataPoint {
                label: format!("obj_{}", i),
                unit: u,
                counit_at_fa: c,
                f_of_unit: u,
                g_of_counit: c,
                unit_at_gb: u,
            }
        })
        .collect();
    verify_triangle_identities(&data, tolerance)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_adjunction() {
        // ε · F(η) = 1 and G(ε) · η = 1.
        // Set η = 2.0, ε = 0.5. Then 0.5 * 2.0 = 1.0. ✓
        let data = vec![AdjunctionDataPoint {
            label: "A".into(),
            unit: 2.0,
            counit_at_fa: 0.5,
            f_of_unit: 2.0,
            g_of_counit: 0.5,
            unit_at_gb: 2.0,
        }];
        let v = verify_triangle_identities(&data, 1e-10);
        assert!(
            v.is_adjunction,
            "Perfect adjunction must verify. Defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_identity_adjunction() {
        // Id ⊣ Id: η = id, ε = id. Both triangles: 1·1 = 1. ✓
        let data = vec![
            AdjunctionDataPoint {
                label: "X".into(),
                unit: 1.0,
                counit_at_fa: 1.0,
                f_of_unit: 1.0,
                g_of_counit: 1.0,
                unit_at_gb: 1.0,
            },
            AdjunctionDataPoint {
                label: "Y".into(),
                unit: 1.0,
                counit_at_fa: 1.0,
                f_of_unit: 1.0,
                g_of_counit: 1.0,
                unit_at_gb: 1.0,
            },
        ];
        let v = verify_triangle_identities(&data, 1e-10);
        assert!(v.is_adjunction);
        assert_eq!(v.objects_checked, 2);
    }

    #[test]
    fn test_broken_first_triangle() {
        // ε · F(η) = 0.5 · 1.5 = 0.75 ≠ 1.
        let data = vec![AdjunctionDataPoint {
            label: "A".into(),
            unit: 1.0,
            counit_at_fa: 0.5,
            f_of_unit: 1.5,
            g_of_counit: 1.0,
            unit_at_gb: 1.0,
        }];
        let v = verify_triangle_identities(&data, 1e-10);
        assert!(
            !v.first_triangle_ok,
            "Broken first triangle must be detected"
        );
        assert!(!v.is_adjunction);
    }

    #[test]
    fn test_broken_second_triangle() {
        // First triangle: 0.5 * 2.0 = 1.0 ✓
        // Second triangle: 0.3 * 2.0 = 0.6 ≠ 1.0 ✗
        let data = vec![AdjunctionDataPoint {
            label: "A".into(),
            unit: 2.0,
            counit_at_fa: 0.5,
            f_of_unit: 2.0,
            g_of_counit: 0.3,
            unit_at_gb: 2.0,
        }];
        let v = verify_triangle_identities(&data, 1e-10);
        assert!(v.first_triangle_ok, "First triangle should pass");
        assert!(
            !v.second_triangle_ok,
            "Broken second triangle must be detected"
        );
        assert!(!v.is_adjunction);
    }

    #[test]
    fn test_free_forgetful_convenience() {
        // η = 1, ε = 1 → triangle: 1*1 = 1. ✓
        let v = verify_free_forgetful_adjunction(&[1.0, 1.0, 1.0], &[1.0, 1.0, 1.0], 1e-10);
        assert!(v.is_adjunction);
        assert_eq!(v.objects_checked, 3);
    }
}
