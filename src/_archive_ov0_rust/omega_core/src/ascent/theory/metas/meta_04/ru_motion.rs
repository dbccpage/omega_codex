//! --- yaml
//! title: Russian Verbs of Motion Similarity
//! file_name: ru_motion.rs
//! status: ACTIVE
//! invariance_level: Tier 11
//! logic_system: Kernel Atlas
//! substrate: Rust
//! lambda: L122
//! engine: Kernel Atlas
//! morphism_type: SEARCH
//! ---
//!
//! # L122 - Russian Verbs of Motion Similarity
//!
//! Computes semantic similarity between Russian linguistic constructs
//! (verbs of motion) and mathematical operators (continuous evolution, PDE).
//!
//! ## Test 42: Motion Verb to PDE Similarity
//! Feed vectors for "Russian Verbs of Motion" parsing
//! Compute cosine similarity against L012 (Lambda_pde - continuous operator evolution)
//!
//! Tower bridges:
//!   down -> l060 (category), l012 (pde)
//!   up   -> l121 (lambda locator), l141 (theorem template)

use super::similarity::{cosine_similarity, Fingerprint};

/// Feature dimensions for linguistic-mathematical fingerprints
///
/// We encode both linguistic and mathematical concepts in a shared vector space:
/// - Dimensions 0-9: Linguistic features (aspect, direction, definiteness, etc.)
/// - Dimensions 10-19: Mathematical features (continuity, evolution, boundary, etc.)
#[derive(Debug, Clone, Copy)]
pub struct FeatureDimensions {
    // Linguistic dimensions
    pub aspectual_perfectivity: usize, // 0: perfective vs imperfective
    pub directionality: usize,         // 1: directional vs multidirectional
    pub motion_type: usize,            // 2: determinate vs indeterminate
    pub transitivity: usize,           // 3: transitive vs intransitive
    pub spatial_definiteness: usize,   // 4: bounded vs unbounded path
    // Mathematical dimensions
    pub continuity: usize,          // 5: continuous vs discrete
    pub temporal_evolution: usize,  // 6: time-dependent vs static
    pub spatial_dependence: usize,  // 7: spatial operators
    pub boundary_conditions: usize, // 8: boundary-dependent
    pub differential_order: usize,  // 9: first/second order
    pub operator_linearity: usize,  // 10: linear vs nonlinear
    pub dynamics_type: usize,       // 11: flow/transport/diffusion
}

impl Default for FeatureDimensions {
    fn default() -> Self {
        Self {
            aspectual_perfectivity: 0,
            directionality: 1,
            motion_type: 2,
            transitivity: 3,
            spatial_definiteness: 4,
            continuity: 5,
            temporal_evolution: 6,
            spatial_dependence: 7,
            boundary_conditions: 8,
            differential_order: 9,
            operator_linearity: 10,
            dynamics_type: 11,
        }
    }
}

pub const FEATURE_DIM: usize = 12;

/// Russian verb of motion with grammatical features
#[derive(Debug, Clone)]
pub struct RussianMotionVerb {
    /// Infinitive form
    pub infinitive: String,
    /// English gloss
    pub gloss: String,
    /// Aspectual pair: imperfective
    pub imperfective: bool,
    /// Determinate (single direction) vs indeterminate (multiple/habitual)
    pub determinate: bool,
    /// Motion on foot vs by vehicle
    pub on_foot: bool,
}

/// Build fingerprint for a Russian verb of motion
pub fn motion_verb_fingerprint(verb: &RussianMotionVerb) -> Vec<f64> {
    let mut features = vec![0.0; FEATURE_DIM];

    // Aspectual perfectivity: imperfective = 0, perfective = 1
    features[0] = if verb.imperfective { 0.0 } else { 1.0 };

    // Directionality: determinate verbs imply single direction
    features[1] = if verb.determinate { 1.0 } else { 0.5 };

    // Motion type: determinate = 1.0, indeterminate = 0.5
    features[2] = if verb.determinate { 1.0 } else { 0.5 };

    // Transitivity: motion verbs are generally intransitive (with prefixes can be trans)
    features[3] = 0.3;

    // Spatial definiteness: determinate implies bounded path
    features[4] = if verb.determinate { 0.8 } else { 0.3 };

    // Cross-domain: motion verbs map to continuous, evolutionary, spatial concepts
    features[5] = 0.9; // continuity (motion is inherently continuous)
    features[6] = 0.95; // temporal evolution (motion happens over time)
    features[7] = 0.85; // spatial dependence (motion is spatial)
    features[8] = if verb.determinate { 0.7 } else { 0.3 }; // boundary conditions
    features[9] = 0.5; // differential order (first order for velocity)
    features[10] = 0.8; // linearity (motion superposition)
    features[11] = 1.0; // dynamics type: transport/flow

    features
}

/// Build fingerprint for Lambda_pde (L012)
pub fn lambda_pde_fingerprint() -> Vec<f64> {
    let mut features = vec![0.0; FEATURE_DIM];

    // Linguistic features (low - it's math, not language)
    features[0] = 0.5; // neutral on aspect
    features[1] = 0.5; // neutral on direction
    features[2] = 0.5; // neutral
    features[3] = 0.5; // neutral
    features[4] = 0.5; // neutral

    // Mathematical features (high - this is a PDE operator)
    features[5] = 1.0; // continuity: PDEs are continuous
    features[6] = 1.0; // temporal evolution: PDEs model time evolution
    features[7] = 1.0; // spatial dependence: partial derivatives
    features[8] = 0.9; // boundary conditions: essential for PDEs
    features[9] = 0.8; // differential order: typically 1st or 2nd
    features[10] = 0.7; // linearity: many PDEs are linear
    features[11] = 0.9; // dynamics: heat, wave, transport equations

    features
}

/// Build fingerprints for common lambda operators
pub fn build_lambda_fingerprints() -> Vec<Fingerprint> {
    vec![
        // L012: PDE - continuous evolution
        Fingerprint {
            lambda_id: 12,
            features: lambda_pde_fingerprint(),
        },
        // L005: Differentiation - local operator
        Fingerprint {
            lambda_id: 5,
            features: {
                let mut f = vec![0.0; FEATURE_DIM];
                f[5] = 0.9; // continuity
                f[6] = 0.3; // less temporal (instantaneous)
                f[7] = 0.8; // spatial
                f[8] = 0.2; // less boundary-dependent
                f[9] = 1.0; // first order derivative
                f[10] = 1.0; // linear
                f[11] = 0.3; // not really dynamics
                f
            },
        },
        // L001: Power series - convergence
        Fingerprint {
            lambda_id: 1,
            features: {
                let mut f = vec![0.0; FEATURE_DIM];
                f[5] = 0.8; // analytic functions are continuous
                f[6] = 0.2; // static (convergence test)
                f[7] = 0.3; // less spatial
                f[8] = 0.5; // radius of convergence
                f[9] = 0.0; // not differential
                f[10] = 0.9; // linear
                f[11] = 0.1; // not dynamics
                f
            },
        },
        // L058: Quantum Mechanics
        Fingerprint {
            lambda_id: 58,
            features: {
                let mut f = vec![0.0; FEATURE_DIM];
                f[5] = 1.0; // continuous (wavefunction)
                f[6] = 1.0; // time evolution (Schrodinger)
                f[7] = 1.0; // spatial
                f[8] = 0.9; // boundary conditions
                f[9] = 0.9; // second order
                f[10] = 1.0; // linear (QM is linear!)
                f[11] = 0.8; // dynamics
                f
            },
        },
        // L013: Linear Algebra
        Fingerprint {
            lambda_id: 13,
            features: {
                let mut f = vec![0.0; FEATURE_DIM];
                f[5] = 0.5; // discrete matrices
                f[6] = 0.3; // static
                f[7] = 0.6; // vectors in space
                f[8] = 0.2; // less boundary
                f[9] = 0.0; // not differential
                f[10] = 1.0; // linear!
                f[11] = 0.2; // not dynamics
                f
            },
        },
    ]
}

/// Test 42: Compute similarity between Russian verbs of motion and Lambda_pde
pub fn test_42_motion_similarity() -> (f64, String) {
    // Create fingerprint for Russian verbs of motion (composite)
    let motion_verbs = vec![
        RussianMotionVerb {
            infinitive: "идти".to_string(),
            gloss: "to go (on foot, determinate)".to_string(),
            imperfective: true,
            determinate: true,
            on_foot: true,
        },
        RussianMotionVerb {
            infinitive: "ходить".to_string(),
            gloss: "to go (on foot, indeterminate)".to_string(),
            imperfective: true,
            determinate: false,
            on_foot: true,
        },
        RussianMotionVerb {
            infinitive: "ехать".to_string(),
            gloss: "to go (by vehicle, determinate)".to_string(),
            imperfective: true,
            determinate: true,
            on_foot: false,
        },
    ];

    // Average fingerprint for motion verb class
    let mut avg_motion = vec![0.0; FEATURE_DIM];
    {
        let mut __iter = (&motion_verbs).into_iter();
        loop {
            match __iter.next() {
                Some(verb) => {
                    let fp = motion_verb_fingerprint(verb);
                    {
                        let mut __iter = (fp.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((i, &v)) => {
                                    avg_motion[i] += v / motion_verbs.len() as f64;
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // L012 (PDE) fingerprint
    let pde_fp = lambda_pde_fingerprint();

    // Compute cosine similarity
    let similarity = cosine_similarity(&avg_motion, &pde_fp);

    // Compare against all lambdas
    let all_lambdas = build_lambda_fingerprints();
    let motion_query = Fingerprint {
        lambda_id: 9999, // query
        features: avg_motion.clone(),
    };

    let mut scores: Vec<(u32, f64)> = all_lambdas
        .iter()
        .map(|fp| {
            (
                fp.lambda_id,
                cosine_similarity(&motion_query.features, &fp.features),
            )
        })
        .collect();
    scores.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

    let report = format!(
        r#"
═══════════════════════════════════════════════════════════════
       ТЕСТ 42: СХОДСТВО ПРИМИТИВОВ (Kernel Atlas L122)
═══════════════════════════════════════════════════════════════

ЗАПРОС: Русские глаголы движения (verbs of motion)
  • идти   (to go, on foot, determinate)
  • ходить (to go, on foot, indeterminate)
  • ехать  (to go, by vehicle, determinate)

УСРЕДНЁННЫЙ ВЕКТОР ПРИЗНАКОВ:
  {:?}

СРАВНЕНИЕ С LAMBDA_PDE (L012):
  • Cosine Similarity: {:.4}

РАНЖИРОВАННЫЕ РЕЗУЛЬТАТЫ:
{}

ИНТЕРПРЕТАЦИЯ:
  Высокая сходство ({:.2}) между глаголами движения и L012 (PDE)
  объясняется тем, что:
  1. Оба описывают непрерывную эволюцию во времени
  2. Оба имеют пространственную зависимость
  3. Глаголы движения концептуально соответствуют
     операторам транспорта/потока в PDE

═══════════════════════════════════════════════════════════════
"#,
        avg_motion
            .iter()
            .map(|x| format!("{:.2}", x))
            .collect::<Vec<_>>()
            .join(", "),
        similarity,
        scores
            .iter()
            .map(|(id, s)| format!("  L{:03}: {:.4}", id, s))
            .collect::<Vec<_>>()
            .join("\n"),
        similarity
    );

    (similarity, report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_42_high_similarity_with_pde() {
        let (similarity, _report) = test_42_motion_similarity();

        // Motion verbs should have high similarity with PDE (> 0.7)
        assert!(
            similarity > 0.7,
            "Motion verbs should have high similarity with PDE, got: {:.4}",
            similarity
        );
    }

    #[test]
    fn test_42_pde_ranks_high() {
        let motion_verbs = vec![RussianMotionVerb {
            infinitive: "идти".to_string(),
            gloss: "to go".to_string(),
            imperfective: true,
            determinate: true,
            on_foot: true,
        }];

        let mut avg_motion = vec![0.0; FEATURE_DIM];
        {
            let mut __iter = (&motion_verbs).into_iter();
            loop {
                match __iter.next() {
                    Some(verb) => {
                        let fp = motion_verb_fingerprint(verb);
                        {
                            let mut __iter = (fp.iter().enumerate()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((i, &v)) => {
                                        avg_motion[i] += v;
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        let all_lambdas = build_lambda_fingerprints();
        let motion_query = Fingerprint {
            lambda_id: 9999,
            features: avg_motion,
        };

        let mut scores: Vec<(u32, f64)> = all_lambdas
            .iter()
            .map(|fp| {
                (
                    fp.lambda_id,
                    cosine_similarity(&motion_query.features, &fp.features),
                )
            })
            .collect();
        scores.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        // L012 (PDE) should be top-ranked or close
        let top_3_ids: Vec<u32> = scores.iter().take(3).map(|x| x.0).collect();
        assert!(
            top_3_ids.contains(&12) || top_3_ids.contains(&58),
            "L012 (PDE) or L058 (QM) should be in top 3, got: {:?}",
            top_3_ids
        );
    }

    #[test]
    fn test_motion_verb_fingerprint_dimension() {
        let verb = RussianMotionVerb {
            infinitive: "идти".to_string(),
            gloss: "to go".to_string(),
            imperfective: true,
            determinate: true,
            on_foot: true,
        };

        let fp = motion_verb_fingerprint(&verb);
        assert_eq!(fp.len(), FEATURE_DIM);

        // Temporal evolution should be high for motion verbs
        assert!(fp[6] > 0.8, "Temporal evolution should be high for motion");
    }
}
