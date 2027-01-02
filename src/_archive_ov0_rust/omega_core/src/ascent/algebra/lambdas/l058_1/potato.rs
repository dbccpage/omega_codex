//! --- yaml
//! title: potato
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Macroscopic Chemical Topology
//! substrate: Rust
//! ---
//! # A Potato in the Ascent Tower
//!
//! A potato is not a single chemical graph; it is a macroscopic thermodynamic ensemble.
//! In the Ascent Tower, we define it as a Coproduct (Disjoint Union) of two primary
//! topological sectors:
//!
//! 1. The Starch Matrix (Polysaccharide Network): An immense, branched chain of
//!    glucose rings spanning the thermodynamic limit (N -> infinity).
//! 2. The Aqueous Bath (Water): A disconnected topological space comprising M independent
//!    water components (β_0 = M).

/// A single discrete Water molecule component (H2O).
/// Topologically, it is an open tree (O attached to two H).
/// Betti_0 (components) = 1, Betti_1 (cycles) = 0.
#[derive(Debug, Clone)]
pub struct WaterMolecule;

impl WaterMolecule {
    pub fn betti_0(&self) -> usize {
        1
    }
    pub fn betti_1(&self) -> usize {
        0
    }
}

/// A massive Starch Polysaccharide.
/// Formed by N glucose monomers bound by alpha-1,4 and alpha-1,6 glycosidic linkages.
/// Each glucose monomer contains exactly one pyranose ring (β_1 = 1).
/// Therefore, a polymer of N monomers has exactly N topological holes.
#[derive(Debug, Clone)]
pub struct StarchPolymer {
    /// Number of glucose monomer rings in the chain
    pub degree_of_polymerization: usize,
}

impl StarchPolymer {
    pub fn new(dop: usize) -> Self {
        Self {
            degree_of_polymerization: dop,
        }
    }

    /// Because each glucose monomer contributes one non-contractible ring,
    /// Homological independence scales linearly with chain length.
    pub fn betti_1(&self) -> usize {
        self.degree_of_polymerization
    }
}

/// The definition of a Potato in the Ascent Tower:
/// Topologically, a Potato is a Sheaf space composed of a massive Starch matrix
/// immersed in a disconnected bath of Water molecules.
#[derive(Debug, Clone)]
pub struct PotatoTensor {
    pub starch_matrix: Vec<StarchPolymer>,
    pub water_bath: Vec<WaterMolecule>,
}

impl PotatoTensor {
    /// Constructs a standard localized potato patch.
    /// By mass, standard potatoes are ~80% Water and ~20% Starch.
    /// Modeling conceptually via extremely scaled geometric counts.
    pub fn thermodynamic_potato(n_starch_monomers: usize, m_water_molecules: usize) -> Self {
        let starch_strand = StarchPolymer::new(n_starch_monomers);

        Self {
            starch_matrix: vec![starch_strand],
            // 80% water means massive molecular independence
            water_bath: vec![WaterMolecule; m_water_molecules],
        }
    }

    /// Computes the Betti_0 number (Total number of independent connected topological objects)
    /// The potato comprises M independent water molecules + 1 starch matrix frame.
    pub fn betti_0(&self) -> usize {
        self.water_bath.len() + self.starch_matrix.len()
    }

    /// Computes the Betti_1 number (Total number of microscopic topological rings)
    /// Water has no rings. All rings come from the immense network of pyranose (glucose).
    pub fn betti_1(&self) -> usize {
        self.starch_matrix.iter().map(|s| s.betti_1()).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_potato_topology() {
        // A single microscopic voxel of a potato
        let n_glucose_rings = 100_000;
        let m_water_molecules = 800_000;

        let spud = PotatoTensor::thermodynamic_potato(n_glucose_rings, m_water_molecules);

        // Count components
        assert_eq!(
            spud.betti_0(),
            800_001,
            "The potato contains immense disconnected molecular components"
        );

        // Count cycles
        assert_eq!(
            spud.betti_1(),
            100_000,
            "The potato contains immense cyclic homological obstructions from the glucose matrix"
        );
    }
}
