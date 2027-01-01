//! --- yaml
//! title: QFT Beta Function with RU-SCI Output
//! file_name: ru_sci_qft.rs
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Quantum Field Theory
//! substrate: Rust
//! lambda: L059
//! engine: RU-SCI
//! morphism_type: COMPUTE
//! ---
//!
//! # L059 - QFT Beta Function with RU-SCI Translation
//!
//! Computes the 1-loop beta function divergence for phi^4 theory
//! and represents Feynman diagrams via RU-SCI structured text.
//!
//! ## Test 48: Phi^4 Beta Function
//! Compute leading 1-loop beta-function divergence for phi^4 theory.
//! Translate Feynman diagram structure via RU-SCI.
//!
//! Tower bridges:
//!   down -> l058 (QM), l025 (symplectic)
//!   up   -> l066 (TQFT), l097 (BV-BRST)

use super::qft::beta_function_phi4;
use std::f64::consts::PI;

/// Feynman diagram vertex
#[derive(Debug, Clone)]
pub struct Vertex {
    /// Vertex type (phi^4 has 4-point vertices)
    pub valence: u32,
    /// Coupling constant
    pub coupling: f64,
    /// Position in diagram
    pub position: (f64, f64),
}

/// Feynman diagram propagator (internal line)
#[derive(Debug, Clone)]
pub struct Propagator {
    /// Source vertex index
    pub from: usize,
    /// Target vertex index
    pub to: usize,
    /// Momentum (symbolic)
    pub momentum: String,
    /// Mass
    pub mass: f64,
}

/// A Feynman diagram for perturbative QFT
#[derive(Debug, Clone)]
pub struct FeynmanDiagram {
    pub vertices: Vec<Vertex>,
    pub propagators: Vec<Propagator>,
    pub external_legs: u32,
    pub loop_order: u32,
}

impl FeynmanDiagram {
    /// One-loop vacuum bubble
    pub fn one_loop_bubble(coupling: f64, mass: f64) -> Self {
        Self {
            vertices: vec![Vertex {
                valence: 4,
                coupling,
                position: (0.0, 0.0),
            }],
            propagators: vec![Propagator {
                from: 0,
                to: 0,
                momentum: "k".to_string(),
                mass,
            }],
            external_legs: 2,
            loop_order: 1,
        }
    }

    /// One-loop self-energy (sunset diagram)
    pub fn one_loop_self_energy(coupling: f64, mass: f64) -> Self {
        Self {
            vertices: vec![
                Vertex {
                    valence: 4,
                    coupling,
                    position: (-1.0, 0.0),
                },
                Vertex {
                    valence: 4,
                    coupling,
                    position: (1.0, 0.0),
                },
            ],
            propagators: vec![
                Propagator {
                    from: 0,
                    to: 1,
                    momentum: "k".to_string(),
                    mass,
                },
                Propagator {
                    from: 0,
                    to: 1,
                    momentum: "p-k".to_string(),
                    mass,
                },
            ],
            external_legs: 2,
            loop_order: 1,
        }
    }

    /// Compute symmetry factor
    pub fn symmetry_factor(&self) -> f64 {
        // Simplified: for phi^4, symmetry factor is 1/(n!) for n identical propagators
        let n_props = self.propagators.len() as f64;
        1.0 / (1..=(n_props as u32))
            .map(|i| i as f64)
            .product::<f64>()
            .max(1.0)
    }
}

/// One-loop divergence structure
#[derive(Debug, Clone)]
pub struct LoopDivergence {
    /// Degree of divergence (superficial)
    pub superficial_degree: i32,
    /// UV cutoff dependence
    pub uv_structure: String,
    /// Counter-term required
    pub counterterm: String,
}

/// Compute superficial degree of divergence for phi^4 in d=4
pub fn superficial_divergence(diagram: &FeynmanDiagram) -> i32 {
    // D = d*L - 2*I + (d-4)/2 * sum(n_i - 4)
    // For phi^4 in d=4: D = 4 - E where E = external legs
    4 - diagram.external_legs as i32
}

/// One-loop beta function coefficient for phi^4
///
/// beta(lambda) = (3/(16*pi^2)) * lambda^2
///
/// The coefficient comes from:
/// - 1 loop = 1/(16*pi^2) from momentum integral
/// - Combinatorial factor of 3 from phi^4 vertex contractions
pub fn beta_coefficient_phi4() -> f64 {
    3.0 / (16.0 * PI * PI)
}

/// Compute 1-loop correction to the effective coupling
pub fn one_loop_correction(lambda: f64, log_scale_ratio: f64) -> f64 {
    let beta_coef = beta_coefficient_phi4();
    beta_coef * lambda * lambda * log_scale_ratio
}

/// Generate RU-SCI structured text for Feynman diagram
pub fn feynman_diagram_ru_sci(diagram: &FeynmanDiagram) -> String {
    let mut text = String::new();

    text.push_str("ДИАГРАММА ФЕЙНМАНА (RU-SCI формат)\n");
    text.push_str("═══════════════════════════════════\n\n");

    text.push_str(&format!("Порядок петель: {}\n", diagram.loop_order));
    text.push_str(&format!("Внешние линии: {}\n", diagram.external_legs));
    text.push_str(&format!("Число вершин: {}\n", diagram.vertices.len()));
    text.push_str(&format!(
        "Число пропагаторов: {}\n\n",
        diagram.propagators.len()
    ));

    text.push_str("ВЕРШИНЫ:\n");
    {
        let mut __iter = (diagram.vertices.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, v)) => {
                    text.push_str(&format!(
                        "  V{}: валентность={}, связь=λ={:.4}\n",
                        i, v.valence, v.coupling
                    ));
                }
                None => break,
            }
        }
    }

    text.push_str("\nПРОПАГАТОРЫ:\n");
    {
        let mut __iter = (diagram.propagators.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, p)) => {
                    text.push_str(&format!(
                        "  P{}: V{} → V{}, импульс={}, масса={:.4}\n",
                        i, p.from, p.to, p.momentum, p.mass
                    ));
                    text.push_str(&format!(
                        "      Δ({}) = 1/({}² + m²)\n",
                        p.momentum, p.momentum
                    ));
                }
                None => break,
            }
        }
    }

    let div = superficial_divergence(diagram);
    text.push_str(&format!("\nСТЕПЕНЬ РАСХОДИМОСТИ: D = {}\n", div));
    text.push_str(if div >= 0 {
        "→ Диаграмма РАСХОДИТСЯ (требуется регуляризация)\n"
    } else {
        "→ Диаграмма СХОДИТСЯ\n"
    });

    text.push_str(&format!(
        "\nФАКТОР СИММЕТРИИ: {:.4}\n",
        diagram.symmetry_factor()
    ));

    text
}

/// Test 48: Beta function divergence for phi^4
pub fn test_48_beta_function_phi4() -> (f64, LoopDivergence, String) {
    let lambda = 0.1; // Coupling constant
    let mass = 1.0; // Mass

    // Compute beta function
    let beta = beta_function_phi4(lambda);

    // Create representative diagram
    let diagram = FeynmanDiagram::one_loop_self_energy(lambda, mass);

    // Divergence structure
    let div = LoopDivergence {
        superficial_degree: superficial_divergence(&diagram),
        uv_structure: "∫ d⁴k / (k² + m²)² ~ log(Λ²/m²)".to_string(),
        counterterm: "δZ · ∂_μφ ∂^μφ + δm² · φ²".to_string(),
    };

    // Generate RU-SCI report
    let diagram_text = feynman_diagram_ru_sci(&diagram);

    let report = format!(
        r#"
═══════════════════════════════════════════════════════════════════════════
          ТЕСТ 48: БЕТА-ФУНКЦИЯ φ⁴ ТЕОРИИ (QFT L059 + RU-SCI)
═══════════════════════════════════════════════════════════════════════════

ТЕОРИЯ: φ⁴ в d=4 измерениях

ЛАГРАНЖИАН:
    L = ½(∂_μφ)² - ½m²φ² - (λ/4!)φ⁴

БЕТА-ФУНКЦИЯ (1-петлевое приближение):
    β(λ) = dλ/d(log μ) = (3/16π²) λ²

    При λ = {:.4}:
    β(λ) = {:.6}

ФИЗИЧЕСКАЯ ИНТЕРПРЕТАЦИЯ:
    • β > 0 означает, что связь РАСТЁТ с энергией (UV)
    • φ⁴ теория — тривиальная (Landau pole при конечной энергии)
    • Теория требует UV-завершения

{}

СТРУКТУРА РАСХОДИМОСТИ:
    Степень: D = {}
    UV-поведение: {}
    Контрчлен: {}

РЕНОРМГРУППА:
    λ(μ) = λ₀ / (1 - (3λ₀/16π²) log(μ/μ₀))

═══════════════════════════════════════════════════════════════════════════
"#,
        lambda, beta, diagram_text, div.superficial_degree, div.uv_structure, div.counterterm
    );

    (beta, div, report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_48_beta_positive() {
        let (beta, _, _) = test_48_beta_function_phi4();

        assert!(beta > 0.0, "Beta function should be positive for phi^4");
    }

    #[test]
    fn test_48_divergence_degree() {
        let (_, div, _) = test_48_beta_function_phi4();

        // 2-point function in d=4: D = 4 - 2 = 2 (quadratic divergence)
        assert_eq!(div.superficial_degree, 2);
    }

    #[test]
    fn test_48_ru_sci_format() {
        let (_, _, report) = test_48_beta_function_phi4();

        assert!(report.contains("БЕТА-ФУНКЦИЯ"));
        assert!(report.contains("φ⁴"));
        assert!(report.contains("РАСХОДИМОСТИ"));
    }

    #[test]
    fn test_beta_function_scaling() {
        // Beta function should scale as lambda^2
        let lambda1 = 0.1;
        let lambda2 = 0.2;

        let beta1 = beta_function_phi4(lambda1);
        let beta2 = beta_function_phi4(lambda2);

        // beta(2*lambda) should be ~4 * beta(lambda)
        let ratio = beta2 / beta1;
        let expected_ratio = 4.0; // (0.2/0.1)^2

        assert!((ratio - expected_ratio).abs() < 0.01);
    }

    #[test]
    fn test_feynman_diagram_creation() {
        let diagram = FeynmanDiagram::one_loop_self_energy(0.1, 1.0);

        assert_eq!(diagram.loop_order, 1);
        assert_eq!(diagram.vertices.len(), 2);
        assert_eq!(diagram.propagators.len(), 2);
    }
}
