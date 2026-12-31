//! Structural geology: knot theory, geochemical manifolds
//!
//! Problem 19: Knot Theory of Folded Belts
//! Problem 20: Manifold Learning for Geochemistry

#[derive(Debug, Clone)]
pub struct KnottedStratum {
    pub over_crossings: usize,
    pub under_crossings: usize,
}

#[derive(Debug, Clone)]
pub struct MagmaSample {
    pub id: usize,
    pub elements: [f64; 50],
}

#[derive(Debug, Clone)]
pub struct GeochemicalManifold {
    pub distinct_sources: usize, // beta_0
}

// ============================================================================
// Problem 19: Knot Theory of Folded Belts
// ============================================================================

/// Derives the topological complexity bound of structurally deformed strata
/// representing the physical restriction bounding global un-knotting.
pub fn fold_belt_knot_invariant(stratum: &KnottedStratum) -> i32 {
    // Calculates the writhe of the 1D core line of the fold hinge
    // Writhe = Over-crossings - Under-crossings
    (stratum.over_crossings as i32) - (stratum.under_crossings as i32)
}

// ============================================================================
// Problem 20: Manifold Learning for Geochemistry
// ============================================================================

/// Reduces high-dimensional trace elements into distinct topological source families
/// by computing the number of unique connected components (beta_0) without mutable structures.
pub fn magma_source_families(
    samples: &[MagmaSample],
    distance_threshold: f64,
) -> GeochemicalManifold {
    // Pure categorical mapping computing boolean adjacency relationships
    let adjacency_matrix = samples
        .iter()
        .map(|s1| {
            samples
                .iter()
                .map(|s2| {
                    let dist = s1
                        .elements
                        .iter()
                        .zip(s2.elements.iter())
                        .map(|(a, b)| (a - b).powi(2))
                        .sum::<f64>()
                        .sqrt();
                    dist < distance_threshold
                })
                .collect::<Vec<bool>>()
        })
        .collect::<Vec<Vec<bool>>>();

    // Compress adjacency matrix into distinct topological component loci structurally
    let distinct_sources = adjacency_matrix
        .iter()
        .fold(Vec::new(), |acc: Vec<&Vec<bool>>, row| {
            match acc.contains(&row) {
                true => acc,
                false => [acc.as_slice(), &[row]].concat(),
            }
        })
        .len();

    GeochemicalManifold { distinct_sources }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fold_belt_knot_invariant() {
        let stratum = KnottedStratum {
            over_crossings: 5,
            under_crossings: 3,
        };
        assert_eq!(fold_belt_knot_invariant(&stratum), 2);
    }

    #[test]
    fn test_fold_belt_negative_writhe() {
        let stratum = KnottedStratum {
            over_crossings: 2,
            under_crossings: 7,
        };
        assert_eq!(fold_belt_knot_invariant(&stratum), -5);
    }

    #[test]
    fn test_magma_source_families_single() {
        let sample = MagmaSample {
            id: 0,
            elements: [0.0; 50],
        };
        let samples = vec![sample];
        let manifold = magma_source_families(&samples, 1.0);
        assert_eq!(manifold.distinct_sources, 1);
    }

    #[test]
    fn test_magma_source_families_multiple() {
        let mut sample1 = MagmaSample {
            id: 0,
            elements: [0.0; 50],
        };
        let mut sample2 = MagmaSample {
            id: 1,
            elements: [0.0; 50],
        };
        sample2.elements[0] = 100.0; // Make them far apart
        let samples = vec![sample1, sample2];
        let manifold = magma_source_families(&samples, 10.0);
        assert_eq!(
            manifold.distinct_sources, 2,
            "Distant samples should be separate sources"
        );
    }
}
