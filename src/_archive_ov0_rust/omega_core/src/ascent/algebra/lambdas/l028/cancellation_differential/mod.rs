//! --- yaml
//! title: cancellation_differential
//! file_name: cancellation_differential.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! version: 3
//! ---
//!
//! # CancellationDifferential -- Boundary Operator on the Quotient Fock Complex
//!
//! The standard fermionic Fock space for N modes has 2^N configurations (Slater
//! determinants). The partition function Z = Sum_c (-1)^{sigma(c)} w(c) suffers
//! from the sign problem: massive cancellation between terms of opposite sign.
//!
//! This module encodes the **cancellation-compressed differential** -- the
//! boundary operator of the chain complex C_*/P where P identifies configurations
//! that cancel pairwise under the Z2 sign cocycle. The Rust type system enforces
//! that:
//!
//! 1. Only **residue configurations** (those surviving cancellation pairing) are
//!    allocated. Paired configurations are never materialized.
//! 2. The differential d : C_k/P -> C_{k-1}/P skips paired targets, achieving
//!    combinatorial compression at the type level.
//! 3. No code path can accidentally allocate dense C(N,k)-sized vectors.
//!
//! ## Module Structure
//!
//! - `fock_config`: Bitset-based configuration representation (FockConfig, FockConfig128)
//! - `pairing`: Z2 cancellation pairing types (SignedWeight, PairingClass, PairingOracle)
//! - Main module: Quotient chain complex and differential traits

// Sub-modules
pub mod fock_config;
pub mod pairing;

// Re-exports for backward compatibility
pub use fock_config::{FockConfig, FockConfig128, OccupiedModeIter};
pub use pairing::{PairingClass, PairingOracle, PairingStatus, ResidueConfig, SignedWeight};

use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// Quotient Chain Group (C_k / P)
// ============================================================================

/// The quotient chain group C_k / P at degree k.
///
/// Stores ONLY residue configurations (those surviving cancellation pairing).
/// Paired configurations are provably absent: the constructor filters them,
/// and no mutation method exists to add paired entries post-construction.
///
/// # Memory Bound
///
/// `residues.len()` <= C(N,k) with equality only in the worst case
/// (all configurations are residues = maximum frustration = hardest sign
/// problem). In practice, `residues.len()` << C(N,k).
///
/// # Invariant
///
/// For all `r` in `self.residues`: `r.config.popcount() == self.degree as u32`.
#[derive(Clone, Debug)]
pub struct QuotientChainGroup {
    /// Only the unpaired (residue) configurations, stored sparsely.
    ///
    /// This Vec is the SOLE allocation for degree-k data. There is no
    /// shadow dense array. The type system makes it impossible to
    /// accidentally store paired configurations here because:
    /// 1. Construction goes through `from_oracle`, which filters.
    /// 2. No `pub` mutation method exists on this struct.
    residues: Vec<ResidueConfig>,
    /// Degree k of this chain group.
    degree: usize,
}

impl QuotientChainGroup {
    /// Number of residue configurations (= dimension of C_k/P).
    #[inline]
    pub fn dim(&self) -> usize {
        self.residues.len()
    }

    /// Degree k.
    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Immutable access to the residue configurations.
    #[inline]
    pub fn residues(&self) -> &[ResidueConfig] {
        &self.residues
    }

    /// Is this chain group empty (all configurations paired away)?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.residues.is_empty()
    }

    /// Total signed weight of this chain group: Sum_r w(r).
    pub fn total_weight(&self) -> f64 {
        self.residues.iter().map(|r| r.weight.to_f64()).sum()
    }
}

// ============================================================================
// Quotient Chain Complex (the full graded object)
// ============================================================================

/// The full quotient chain complex C_*/P = { C_0/P, C_1/P, ..., C_N/P }.
///
/// This is the graded object on which the cancellation differential acts.
/// Each degree stores only residue configurations.
///
/// # Memory Bound (Total)
///
/// Total memory = Sum_{k=0}^{N} |residues in C_k/P|
///              <= Sum_{k=0}^{N} C(N,k)
///              = 2^N
///
/// with equality iff every configuration is a residue (worst case).
/// This bound is tight: it is the information-theoretic minimum for
/// an arbitrary subset of 2^N configurations.
pub struct QuotientChainComplex {
    /// Chain groups indexed by degree k. `groups[k]` = C_k/P.
    /// Length = N + 1 (degrees 0 through N).
    groups: Vec<QuotientChainGroup>,
    /// Number of fermionic modes N.
    n_modes: usize,
    /// Pairing oracles per degree (for the differential to query targets).
    /// `oracles[k]` covers degree k. Length = N + 1.
    oracles: Vec<PairingOracle>,
}

impl QuotientChainComplex {
    /// Number of modes N.
    #[inline]
    pub fn n_modes(&self) -> usize {
        self.n_modes
    }

    /// Access the chain group at degree k.
    ///
    /// # Panics
    ///
    /// Panics if `k > n_modes`.
    #[inline]
    pub fn group(&self, k: usize) -> &QuotientChainGroup {
        &self.groups[k]
    }

    /// Access the pairing oracle at degree k.
    #[inline]
    pub fn oracle(&self, k: usize) -> &PairingOracle {
        &self.oracles[k]
    }

    /// Total number of residue configurations across all degrees.
    pub fn total_residues(&self) -> usize {
        self.groups.iter().map(|g| g.dim()).sum()
    }

    /// Total number of paired (cancelled) configurations across all degrees.
    pub fn total_paired(&self) -> usize {
        self.oracles.iter().map(|o| o.paired_count()).sum()
    }

    /// Overall compression ratio: 1 - (total_residues / 2^N).
    pub fn compression_ratio(&self) -> f64 {
        let total = 1u128 << self.n_modes; // 2^N (safe for N <= 127)
        1.0 - (self.total_residues() as f64 / total as f64)
    }

    /// Graded dimensions: Vec of (degree, n_residues, n_paired).
    pub fn graded_dimensions(&self) -> Vec<(usize, usize, usize)> {
        self.groups
            .iter()
            .zip(self.oracles.iter())
            .enumerate()
            .map(|(k, (g, o))| (k, g.dim(), o.paired_count()))
            .collect()
    }
}

// ============================================================================
// Hopping Coefficient (typed access to h(i, sigma\{i}))
// ============================================================================

/// The hopping amplitude h(i, target) used in the differential.
///
/// When the differential removes mode i from configuration sigma,
/// the resulting (k-1)-configuration sigma\{i} is weighted by the
/// hopping matrix element connecting mode i to the remaining configuration.
///
/// This is NOT a raw f64: it carries the sign decomposition from the
/// Hamiltonian, ensuring the fermionic sign from mode removal (Koszul)
/// and the hopping sign are composed exactly in Z2.
#[derive(Clone, Copy, Debug)]
pub struct HoppingAmplitude {
    /// Signed hopping coefficient from the Hamiltonian.
    pub weight: SignedWeight,
    /// Source mode index (the mode being removed).
    pub source_mode: u32,
    /// Target configuration (after removal).
    pub target: FockConfig,
}

// ============================================================================
// Differential Output Element
// ============================================================================

/// A single term in the output of the differential d(sigma).
///
/// Represents the contribution: `sign * hopping * [target]` where
/// `[target]` is the equivalence class of the target configuration
/// in C_{k-1}/P.
///
/// # Invariant
///
/// `target.popcount() == source_degree - 1`.
#[derive(Clone, Copy, Debug)]
pub struct DifferentialTerm {
    /// The target residue configuration in C_{k-1}/P.
    pub target: FockConfig,
    /// Combined coefficient: (-1)^{j-1} * h(i_j, sigma\{i_j}) * cocycle_sign.
    pub coefficient: SignedWeight,
}

/// The output of the differential applied to a single residue configuration.
///
/// Contains only terms whose targets are residues in C_{k-1}/P.
/// Terms landing in paired classes are provably absent (filtered by the oracle).
pub struct DifferentialImage {
    /// Source configuration (in C_k/P).
    pub source: FockConfig,
    /// Source degree k.
    pub source_degree: usize,
    /// Non-zero terms landing in residue classes of C_{k-1}/P.
    /// Empty if all face maps land in paired classes (complete cancellation).
    pub terms: Vec<DifferentialTerm>,
}

impl DifferentialImage {
    /// Is the image zero (all terms cancelled)?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Number of surviving (non-cancelled) terms.
    #[inline]
    pub fn n_terms(&self) -> usize {
        self.terms.len()
    }
}

// ============================================================================
// The CancellationDifferential Trait
// ============================================================================

/// The cancellation-compressed boundary operator.
///
/// d : C_k/P --> C_{k-1}/P
///
/// For each residue configuration sigma = {i_1 < i_2 < ... < i_k} in degree k:
///
///   d(sigma) = Sum_{j=1}^{k} (-1)^{j-1} * h(i_j, sigma\{i_j}) * [sigma\{i_j}]
///
/// where `[x]` denotes the equivalence class of x in C_{k-1}/P.
///
/// # Combinatorial Compression
///
/// **INVARIANT**: If sigma\{i_j} belongs to a paired class in C_{k-1}/P, its
/// contribution is exactly zero and is **not computed**. The oracle lookup
/// `oracle.is_residue(sigma\{i_j})` gates the hopping coefficient computation.
/// This is the source of the combinatorial compression: paired targets are
/// skipped at O(1) cost per face, rather than computed and then cancelled at
/// O(hopping) cost.
///
/// # Chain Complex Axiom
///
/// d^2 = 0. The differential of the quotient complex satisfies the chain
/// complex axiom because:
///   1. The unreduced differential satisfies d^2 = 0 (standard simplicial identity).
///   2. The quotient map C_* -> C_*/P is a chain map (pairing is compatible
///      with the differential: if sigma is paired, all faces of sigma land in
///      paired or zero classes).
///   3. Therefore d^2 = 0 descends to the quotient.
///
/// Implementors MUST verify d^2 = 0 in debug builds.
pub trait CancellationDifferential {
    /// Apply the compressed differential to a single residue configuration.
    ///
    /// # Arguments
    ///
    /// * `source` - A residue configuration in C_k/P (popcount = k).
    /// * `source_degree` - The degree k (redundant with popcount, for safety).
    /// * `target_oracle` - The pairing oracle for degree k-1 (target degree).
    ///
    /// # Returns
    ///
    /// The image d(source) as a list of `DifferentialTerm`s, containing only
    /// terms whose targets are residues in C_{k-1}/P.
    ///
    /// # Complexity
    ///
    /// O(k) face map evaluations, each gated by an O(1) oracle lookup.
    /// Paired targets are skipped without computing the hopping amplitude.
    /// Total: O(k) time, O(|surviving terms|) space.
    fn apply_single(
        &self,
        source: &ResidueConfig,
        source_degree: usize,
        target_oracle: &PairingOracle,
    ) -> DifferentialImage;

    /// Apply the compressed differential to an entire chain group.
    ///
    /// d : C_k/P --> C_{k-1}/P
    ///
    /// # Arguments
    ///
    /// * `source_group` - The quotient chain group at degree k.
    /// * `target_oracle` - The pairing oracle for degree k-1.
    ///
    /// # Returns
    ///
    /// A new `QuotientChainGroup` at degree k-1 representing the image.
    /// The result is collected and deduplicated: multiple source residues
    /// may map to the same target residue, and their coefficients are summed.
    ///
    /// # Memory
    ///
    /// Allocates at most `target_oracle.residue_count()` entries in the output.
    /// This is bounded by C(N, k-1) but in practice much smaller.
    ///
    /// # Invariant
    ///
    /// The output contains no paired configurations (enforced by the oracle gate).
    fn apply_group(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
    ) -> QuotientChainGroup;

    /// Verify the chain complex axiom d^2 = 0 on the quotient complex.
    ///
    /// Checks that for every residue sigma in C_k/P:
    ///   d(d(sigma)) = 0 in C_{k-2}/P
    ///
    /// # Arguments
    ///
    /// * `complex` - The full quotient chain complex.
    /// * `k` - The degree to check (must be >= 2).
    ///
    /// # Returns
    ///
    /// `true` iff d^2 = 0 for all residues in degree k.
    /// This is O(dim(C_k/P) * k * (k-1)) and should be called in debug builds.
    fn verify_d_squared_zero(&self, complex: &QuotientChainComplex, k: usize) -> bool;
}

// ============================================================================
// Compression Statistics (diagnostic)
// ============================================================================

/// Diagnostic summary of the cancellation compression achieved.
///
/// Produced after building the quotient complex, before running the
/// differential. Useful for:
///   - Validating that compression is non-trivial (otherwise the sign
///     problem is truly hard and no shortcut exists).
///   - Comparing compression across different Hamiltonians/temperatures.
///   - Detecting the percolation transition where compression drops.
#[derive(Clone, Debug)]
pub struct CompressionReport {
    /// Number of modes N.
    pub n_modes: usize,
    /// Full Fock space dimension 2^N.
    pub full_dimension: u128,
    /// Per-degree statistics: (k, n_residues, n_paired, compression_ratio).
    pub per_degree: Vec<DegreeStats>,
    /// Total residues across all degrees.
    pub total_residues: usize,
    /// Total paired across all degrees.
    pub total_paired: usize,
    /// Overall compression: 1 - total_residues / 2^N.
    pub overall_compression: f64,
}

/// Per-degree compression statistics.
#[derive(Clone, Debug)]
pub struct DegreeStats {
    /// Degree k.
    pub degree: usize,
    /// Binomial coefficient C(N, k) = full dimension of uncompressed C_k.
    pub binomial: u128,
    /// Number of residue configurations.
    pub n_residues: usize,
    /// Number of paired configurations.
    pub n_paired: usize,
    /// Compression ratio at this degree: 1 - n_residues / C(N,k).
    pub compression: f64,
}

impl fmt::Display for CompressionReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "CancellationDifferential Compression Report")?;
        writeln!(
            f,
            "  N = {} modes, full Fock space = 2^{} = {}",
            self.n_modes, self.n_modes, self.full_dimension
        )?;
        writeln!(
            f,
            "  Total residues: {} / {} ({:.2}% compression)",
            self.total_residues,
            self.full_dimension,
            self.overall_compression * 100.0
        )?;
        writeln!(f)?;
        writeln!(
            f,
            "  {:>4} {:>12} {:>10} {:>10} {:>10}",
            "k", "C(N,k)", "residues", "paired", "compress"
        )?;
        writeln!(f, "  {}", "-".repeat(50))?;
        for d in &self.per_degree {
            writeln!(
                f,
                "  {:>4} {:>12} {:>10} {:>10} {:>9.2}%",
                d.degree,
                d.binomial,
                d.n_residues,
                d.n_paired,
                d.compression * 100.0
            )?;
        }
        Ok(())
    }
}

// ============================================================================
// Builder Trait (construction of the quotient complex)
// ============================================================================

/// Builder for the quotient chain complex from a Hamiltonian and temperature.
///
/// The building process has three phases:
///
/// 1. **Enumerate**: Generate all k-fermion configurations (bitmasks with
///    popcount = k) and compute their Boltzmann weights.
///
/// 2. **Pair**: Identify cancellation pairs using the Z2 cocycle.
///    Two configurations are paired iff they have equal |w| and opposite signs.
///    Build the `PairingOracle` for each degree.
///
/// 3. **Filter**: Retain only residue configurations in each `QuotientChainGroup`.
///
/// # Memory Safety
///
/// Phase 1 generates configurations lazily (one degree at a time).
/// Phase 2 uses a hash map keyed by (|w|, degree) for O(1) partner lookup.
/// Phase 3 discards paired configurations immediately.
///
/// At no point is a dense C(N,k)-sized array allocated unless C(N,k) = R_k
/// (all configurations are residues).
pub trait QuotientComplexBuilder {
    /// Build the quotient chain complex from a Hamiltonian at inverse
    /// temperature beta.
    ///
    /// # Arguments
    ///
    /// * `n_modes` - Number of fermionic modes N (must be <= 64).
    /// * `beta` - Inverse temperature (for Boltzmann weight computation).
    ///
    /// # Returns
    ///
    /// The quotient complex C_*/P together with a compression report.
    ///
    /// # Errors
    ///
    /// Returns `Err` if N > 64 (use the u128 variant for larger systems).
    fn build(
        &self,
        n_modes: usize,
        beta: f64,
    ) -> Result<(QuotientChainComplex, CompressionReport), BuildError>;
}

/// Errors during quotient complex construction.
#[derive(Clone, Debug)]
pub enum BuildError {
    /// N exceeds the maximum supported by FockConfig (64 for u64, 128 for u128).
    TooManyModes {
        n_modes: usize,
        max_supported: usize,
    },
    /// A configuration has NaN or infinite Boltzmann weight.
    InvalidWeight { config_bits: u64, weight: f64 },
    /// The d^2 = 0 verification failed (indicates a bug in pairing logic).
    ChainComplexAxiomViolation { degree: usize, witness: FockConfig },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::TooManyModes {
                n_modes,
                max_supported,
            } => {
                write!(
                    f,
                    "too many modes: N={} exceeds max={}",
                    n_modes, max_supported
                )
            }
            BuildError::InvalidWeight {
                config_bits,
                weight,
            } => {
                write!(
                    f,
                    "invalid Boltzmann weight {} for config {:#x}",
                    weight, config_bits
                )
            }
            BuildError::ChainComplexAxiomViolation { degree, witness } => {
                write!(f, "d^2 != 0 at degree {} for config {:?}", degree, witness)
            }
        }
    }
}

impl std::error::Error for BuildError {}

// ============================================================================
// Sector-Projected Differential
// ============================================================================

/// A sector-projected variant of the differential that restricts to a single
/// parity sector (even or odd fermion number).
///
/// Motivation: For sector-stoquastic Hamiltonians (bipartite rings with
/// beta_1 >= 1, per lambda-Omega-071), the odd-parity sector is sign-free
/// after Marshall transform. The differential restricted to this sector
/// has enhanced compression.
///
/// This trait extends [`CancellationDifferential`] with sector projection.
pub trait SectorProjectedDifferential: CancellationDifferential {
    /// Apply the differential restricted to a parity sector.
    ///
    /// Only source configurations with `config.popcount() % 2 == sector`
    /// are included, and only target residues in the same parity sector
    /// are retained.
    ///
    /// # Arguments
    ///
    /// * `source_group` - The full quotient chain group at degree k.
    /// * `target_oracle` - The pairing oracle for degree k-1.
    /// * `sector` - The parity sector to restrict to (Even or Odd).
    ///
    /// # Returns
    ///
    /// The sector-restricted image in C_{k-1}/P.
    fn apply_sector(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
        sector: Parity,
    ) -> QuotientChainGroup;
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::linear::SignAccumulator;

    #[test]
    fn fock_config_basic() {
        // |0,2> = bits 0b101 = 5, k=2
        let c = FockConfig::new(0b101, 2);
        assert_eq!(c.popcount(), 2);
        assert!(c.is_occupied(0));
        assert!(!c.is_occupied(1));
        assert!(c.is_occupied(2));
    }

    #[test]
    fn fock_config_remove_mode() {
        // |0,1,3> = 0b1011, k=3. Remove mode 1.
        let c = FockConfig::new(0b1011, 3);
        let (c2, sign) = c.remove_mode(1);
        // After removing mode 1: |0,3> = 0b1001
        assert_eq!(c2.bits(), 0b1001);
        assert_eq!(c2.popcount(), 2);
        // Modes below 1: only mode 0 is occupied -> 1 mode -> Odd sign
        assert_eq!(sign, Parity::Odd);
    }

    #[test]
    fn fock_config_remove_mode_zero_below() {
        // |1,2> = 0b110, k=2. Remove mode 1.
        let c = FockConfig::new(0b110, 2);
        let (c2, sign) = c.remove_mode(1);
        // After removing mode 1: |2> = 0b100
        assert_eq!(c2.bits(), 0b100);
        // Modes below 1: bit 0 is 0 -> 0 modes -> Even sign
        assert_eq!(sign, Parity::Even);
    }

    #[test]
    fn fock_config_occupied_modes_iter() {
        let c = FockConfig::new(0b10110, 3);
        let modes: Vec<u32> = c.occupied_modes().collect();
        assert_eq!(modes, vec![1, 2, 4]);
    }

    #[test]
    #[should_panic(expected = "popcount")]
    fn fock_config_degree_mismatch_panics() {
        let _c = FockConfig::new(0b111, 2); // popcount=3 != 2
    }

    #[test]
    #[should_panic(expected = "not occupied")]
    fn fock_config_remove_unoccupied_panics() {
        let c = FockConfig::new(0b101, 2);
        let _ = c.remove_mode(1); // mode 1 is not occupied
    }

    #[test]
    fn signed_weight_decomposition() {
        let w = SignedWeight::new(Parity::Odd, 3.14);
        assert!((w.to_f64() - (-3.14)).abs() < 1e-15);
        assert!(!w.is_zero());

        let z = SignedWeight::ZERO;
        assert!(z.is_zero());
        assert!((z.to_f64()).abs() < 1e-15);
    }

    #[test]
    fn pairing_class_residue_has_weight() {
        let c = FockConfig::new(0b11, 2);
        let w = SignedWeight::new(Parity::Even, 1.0);
        let pc = PairingClass::residue(c, w, Parity::Even);
        assert!(pc.is_residue());
        assert!(!pc.is_paired());
        assert!(!pc.net_weight().is_zero());
    }

    #[test]
    fn pairing_class_paired_has_zero_weight() {
        let c = FockConfig::new(0b11, 2);
        let pc = PairingClass::paired(c, Parity::Even);
        assert!(pc.is_paired());
        assert!(!pc.is_residue());
        // Key invariant: paired class ALWAYS has zero weight
        assert!(pc.net_weight().is_zero());
    }

    #[test]
    fn quotient_chain_group_empty_is_zero() {
        let g = QuotientChainGroup {
            residues: vec![],
            degree: 3,
        };
        assert!(g.is_zero());
        assert_eq!(g.dim(), 0);
    }
}
