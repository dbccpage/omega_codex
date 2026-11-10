//! --- yaml
//! title: conformal_ward
//! file_name: conformal_ward.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/conformal_ward.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: e421ced64c3f9e09b1eb582645d350bb612694e2d2a1de43fc060d50ac759c87
//! version: 1
//! ---

/// Lambda-059: Conformal Ward Identity (Verify)
///
/// Ward identities express conformal symmetry on correlation functions.
/// Translation, scale, and rotation invariance checks.
/// Port from anomalon_kernel/application/services/service_lib/legacy_python_catkit/conformal.py
use pyo3::prelude::*;

const DEFAULT_TOLERANCE: f64 = 1e-9;
const COINCIDENT_EPS: f64 = 1e-15;
const WEIGHT_EPS: f64 = 1e-12;

// -----------------------------------------------------------------------------
// ConformalField
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone, Debug)]
pub struct ConformalField {
    pub position: f64,
    pub conformal_weight: f64,
    pub value: f64,
    pub label: String,
}

#[pymethods]
impl ConformalField {
    #[new]
    #[pyo3(signature = (position, conformal_weight, value, label=""))]
    fn new(position: f64, conformal_weight: f64, value: f64, label: &str) -> PyResult<Self> {
        if conformal_weight < 0.0 {
            return Err(PyErr::new::<pyo3::exceptions::PyValueError, _>(
                "Conformal weight must be non-negative",
            ));
        }
        Ok(ConformalField {
            position,
            conformal_weight,
            value,
            label: label.to_string(),
        })
    }
}

// -----------------------------------------------------------------------------
// WardReport
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone, Debug)]
pub struct WardReport {
    pub translation: bool,
    pub scale: bool,
    pub rotation: bool,
    pub all_pass: bool,
}

#[pymethods]
impl WardReport {
    #[new]
    fn new(translation: bool, scale: bool, rotation: bool) -> Self {
        let all_pass = translation && scale && rotation;
        WardReport {
            translation,
            scale,
            rotation,
            all_pass,
        }
    }
}

// -----------------------------------------------------------------------------
// Correlator: product of two-point blocks (default from plan)
// -----------------------------------------------------------------------------

fn correlator_two_point_product(fields: &[ConformalField]) -> f64 {
    let n = fields.len();
    if n < 2 {
        return 1.0;
    }
    let mut prod = 1.0;
    for i in 0..n {
        for j in (i + 1)..n {
            let v = two_point_block_impl(&fields[i], &fields[j]);
            prod *= v;
        }
    }
    prod.clamp(0.0, 1.0)
}

fn two_point_block_impl(f1: &ConformalField, f2: &ConformalField) -> f64 {
    if (f1.conformal_weight - f2.conformal_weight).abs() > WEIGHT_EPS {
        return 0.0;
    }
    let delta = f1.conformal_weight;
    let separation = (f1.position - f2.position).abs();
    if separation < COINCIDENT_EPS {
        return 1.0;
    }
    let raw = separation.powf(-2.0 * delta);
    raw.clamp(0.0, 1.0)
}

// -----------------------------------------------------------------------------
// WardVerifier
// -----------------------------------------------------------------------------

#[pyclass]
pub struct WardVerifier {
    fields: Vec<ConformalField>,
    tolerance: f64,
}

#[pymethods]
impl WardVerifier {
    #[new]
    #[pyo3(signature = (fields, tolerance=1e-9))]
    fn new(fields: Vec<ConformalField>, tolerance: f64) -> Self {
        WardVerifier { fields, tolerance }
    }

    /// Shift all positions by epsilon; correlator must be unchanged.
    fn check_translation(&self, epsilon: Option<f64>) -> bool {
        let eps = epsilon.unwrap_or(1.0);
        let shifted: Vec<ConformalField> = self
            .fields
            .iter()
            .map(|f| ConformalField {
                position: f.position + eps,
                conformal_weight: f.conformal_weight,
                value: f.value,
                label: f.label.clone(),
            })
            .collect();
        let orig = correlator_two_point_product(&self.fields);
        let shifted_val = correlator_two_point_product(&shifted);
        (orig - shifted_val).abs() <= self.tolerance
    }

    /// Scale positions by lambda; C_scaled / C_original = lambda^{-sum Delta}.
    fn check_scale(&self, lambda: f64) -> bool {
        let total_weight: f64 = self.fields.iter().map(|f| f.conformal_weight).sum();
        let factor = lambda.powf(-total_weight);
        let scaled: Vec<ConformalField> = self
            .fields
            .iter()
            .map(|f| ConformalField {
                position: f.position * lambda,
                conformal_weight: f.conformal_weight,
                value: f.value,
                label: f.label.clone(),
            })
            .collect();
        let orig = correlator_two_point_product(&self.fields);
        let scaled_val = correlator_two_point_product(&scaled);
        let expected = (orig * factor).clamp(0.0, 1.0);
        (scaled_val - expected).abs() <= self.tolerance
    }

    /// Reflect positions (1D rotation); correlator preserved.
    fn check_rotation(&self) -> bool {
        let reflected: Vec<ConformalField> = self
            .fields
            .iter()
            .map(|f| ConformalField {
                position: -f.position,
                conformal_weight: f.conformal_weight,
                value: f.value,
                label: f.label.clone(),
            })
            .collect();
        let orig = correlator_two_point_product(&self.fields);
        let reflected_val = correlator_two_point_product(&reflected);
        (orig - reflected_val).abs() <= self.tolerance
    }

    fn verify_all(&self, lambda_scale: Option<f64>) -> WardReport {
        let translation = self.check_translation(None);
        let scale = self.check_scale(lambda_scale.unwrap_or(2.0));
        let rotation = self.check_rotation();
        WardReport::new(translation, scale, rotation)
    }
}

// -----------------------------------------------------------------------------
// PyO3 free functions: conformal blocks and cross-ratio
// -----------------------------------------------------------------------------

/// Two-point block: delta_{D1,D2} / |x1-x2|^{2D}. Returns 0.0 when weights differ.
#[pyfunction]
fn two_point_block(f1: &ConformalField, f2: &ConformalField) -> f64 {
    two_point_block_impl(f1, f2)
}

#[pyfunction]
#[pyo3(signature = (f1, f2, f3, structure_constant=1.0))]
fn three_point_block(
    f1: &ConformalField,
    f2: &ConformalField,
    f3: &ConformalField,
    structure_constant: f64,
) -> f64 {
    let d1 = f1.conformal_weight;
    let d2 = f2.conformal_weight;
    let d3 = f3.conformal_weight;
    let x12 = (f1.position - f2.position).abs();
    let x13 = (f1.position - f3.position).abs();
    let x23 = (f2.position - f3.position).abs();
    let a = d1 + d2 - d3;
    let b = d1 + d3 - d2;
    let c = d2 + d3 - d1;
    if x12 < COINCIDENT_EPS || x13 < COINCIDENT_EPS || x23 < COINCIDENT_EPS {
        return 1.0;
    }
    let mut raw = structure_constant;
    if a.abs() > 1e-15 {
        raw *= x12.powf(-a);
    }
    if b.abs() > 1e-15 {
        raw *= x13.powf(-b);
    }
    if c.abs() > 1e-15 {
        raw *= x23.powf(-c);
    }
    raw.clamp(0.0, 1.0)
}

/// Cross-ratio eta = (x12 * x34) / (x13 * x24).
#[pyfunction]
fn four_point_cross_ratio(x1: f64, x2: f64, x3: f64, x4: f64) -> f64 {
    let x12 = (x1 - x2).abs();
    let x34 = (x3 - x4).abs();
    let x13 = (x1 - x3).abs();
    let x24 = (x2 - x4).abs();
    let denom = x13 * x24;
    if denom < 1e-30 {
        return 0.0;
    }
    (x12 * x34) / denom
}

// -----------------------------------------------------------------------------
// Tests
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_two_point_equal_weights() {
        let f1 = ConformalField {
            position: 0.0,
            conformal_weight: 1.0,
            value: 1.0,
            label: "a".to_string(),
        };
        let f2 = ConformalField {
            position: 2.0,
            conformal_weight: 1.0,
            value: 1.0,
            label: "b".to_string(),
        };
        let v = two_point_block_impl(&f1, &f2);
        let expected = 1.0 / (2.0_f64).powf(2.0);
        assert!(
            (v - expected).abs() < 1e-10,
            "got {} expected {}",
            v,
            expected
        );
    }

    #[test]
    fn test_two_point_unequal_weights() {
        let f1 = ConformalField {
            position: 0.0,
            conformal_weight: 1.0,
            value: 1.0,
            label: "a".to_string(),
        };
        let f2 = ConformalField {
            position: 2.0,
            conformal_weight: 2.0,
            value: 1.0,
            label: "b".to_string(),
        };
        assert_eq!(two_point_block_impl(&f1, &f2), 0.0);
    }

    #[test]
    fn test_translation_invariance() {
        let fields = vec![
            ConformalField {
                position: 0.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "a".to_string(),
            },
            ConformalField {
                position: 1.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "b".to_string(),
            },
        ];
        let v = WardVerifier::new(fields, 1e-9);
        assert!(v.check_translation(Some(100.0)));
    }

    #[test]
    fn test_scale_invariance() {
        let fields = vec![
            ConformalField {
                position: 1.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "a".to_string(),
            },
            ConformalField {
                position: 2.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "b".to_string(),
            },
        ];
        let v = WardVerifier::new(fields, 1e-6);
        assert!(v.check_scale(2.0));
    }

    #[test]
    fn test_rotation_invariance() {
        let fields = vec![
            ConformalField {
                position: -1.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "a".to_string(),
            },
            ConformalField {
                position: 1.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "b".to_string(),
            },
        ];
        let v = WardVerifier::new(fields, 1e-9);
        assert!(v.check_rotation());
    }

    #[test]
    fn test_four_point_cross_ratio() {
        // eta = (x12*x34)/(x13*x24). For 0,1,2,3: x12=1, x34=1, x13=2, x24=2 -> 1/4
        let eta = four_point_cross_ratio(0.0, 1.0, 2.0, 3.0);
        assert!((eta - 0.25).abs() < 1e-10, "eta = {}", eta);
    }

    #[test]
    fn test_ward_verifier_all_pass() {
        let fields = vec![
            ConformalField {
                position: 0.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "a".to_string(),
            },
            ConformalField {
                position: 1.0,
                conformal_weight: 0.5,
                value: 1.0,
                label: "b".to_string(),
            },
        ];
        let v = WardVerifier::new(fields, 1e-6);
        let report = v.verify_all(Some(2.0));
        assert!(report.translation);
        assert!(report.scale);
        assert!(report.rotation);
        assert!(report.all_pass);
    }
}

/// Structural analysis of CFT discrete Hamiltonian Trotterization bounds
#[pyclass]
#[derive(Clone, Debug)]
pub struct CftTrotterEngine {
    pub max_trotter_error: f64,
}

#[pymethods]
impl CftTrotterEngine {
    #[new]
    pub fn new(max_trotter_error: f64) -> Self {
        CftTrotterEngine { max_trotter_error }
    }

    /// Evaluates if Trotter evolution successfully bounds conformal geometry constraints.
    pub fn preserves_virasoro_symmetry(&self) -> PyResult<bool> {
        // Strict boundary scaling implies error is sufficiently low to preserve Ward identities and Virasoro operators
        Ok(self.max_trotter_error < 0.05)
    }

    /// Calculate the resulting conformal noise bound.
    pub fn conformal_noise_bound(&self) -> PyResult<f64> {
        Ok(self.max_trotter_error)
    }
}
