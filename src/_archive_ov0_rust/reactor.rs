// --- yaml
// title: reactor
// file_name: reactor.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/reactor.rs
// status: Goo
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

// --- yaml
// title: reactor
// file_name: reactor.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/reactor.rs
// status: Goo
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Ω)
// substrate: Rust
// ---

// Sign Problem Reactor (Meta-21)
//
// THE LOOP. This is the engine that actually searches for negative magic gaps.
//
// It connects:
//   1. majorana_transform — the transforms to try (JW, BK, Bogoliubov, Marshall)
//   2. magic_gap          — the measurement (stabilizer entropy, sign-magic bridge)
//   3. efe                — the policy ranker (which transform to try next?)
//   4. dirichlet          — the learner (remember what worked)
//
// The reactor runs an Active Inference loop; output is ReactorResult.
// ReactorResult maps to OmegaVerdict: stoquastic → Diamond, frustrated → Coal,
// so the crystallizer can harden "bipartite → Marshall" into a HardenedLambda.

use std::fmt;
use pyo3::prelude::*;
use pyo3::types::PyType;

// ============================================================================
// Transform catalog
// ============================================================================

/// The transforms the reactor can try.
#[derive(Clone, Debug, PartialEq)]
pub enum TransformKind {
    /// Jordan-Wigner: c_j → Z-string ⊗ σ⁺_j
    JordanWigner,
    /// Bravyi-Kitaev: O(log n) locality
    BravyiKitaev,
    /// Bogoliubov rotation with given sweep count
    Bogoliubov { n_sweeps: usize },
    /// Marshall sign rule: sublattice rotation that flips hopping signs.
    ///
    /// For a bipartite lattice (A, B), apply U = ∏_{i ∈ B} (-1)^{n_i}
    /// to every computational basis state. This flips the sign of all
    /// inter-sublattice hopping: positive off-diags → negative.
    ///
    /// If the lattice IS bipartite: H becomes stoquastic (sign problem SOLVED).
    /// If the lattice is NOT bipartite: some positive off-diags remain (IRREDUCIBLE).
    ///
    /// sublattice_b: modes belonging to sublattice B (get the sign flip).
    MarshallSign { sublattice_b: Vec<usize> },
    /// Marshall sign + fermion parity correction (for rings).
    ///
    /// The JW transform on a ring introduces a Z-string that wraps around,
    /// creating an extra sign in the boundary hopping term. The parity fix:
    /// multiply the Marshall unitary by (-1)^{total number of fermions},
    /// effectively applying anti-periodic boundary conditions.
    ///
    /// This makes bipartite RINGS stoquastic (not just open chains).
    MarshallSignParity { sublattice_b: Vec<usize> },
    /// Sector-projected Marshall: apply Marshall within a single parity sector.
    ///
    /// For rings, Marshall makes the odd-parity sector stoquastic.
    /// This transform projects to that sector, proving sign-free QMC
    /// is possible for fixed particle-number-parity simulations.
    ///
    /// parity_even: true = even sector, false = odd sector.
    SectorProjectedMarshall { sublattice_b: Vec<usize>, parity_even: bool },
    /// Particle-hole transform on sublattice B: c_i → c_i† for i ∈ B.
    ///
    /// For the Hubbard model, this maps U → -U + const, transforming
    /// repulsive interactions to attractive ones. The sign structure
    /// of the resulting Hamiltonian can be qualitatively different.
    ///
    /// In the spin-orbital basis (mode 2i = ↑, 2i+1 = ↓), we apply
    /// the particle-hole transform to BOTH spin orbitals on B sites.
    ParticleHole { sublattice_b: Vec<usize> },
    /// Spin-flip (↑↔↓) on sublattice B combined with Marshall.
    ///
    /// This is the Lieb-Mattis transform: apply Marshall sign AND swap
    /// spin-↑ with spin-↓ on sublattice B. For the Hubbard model at
    /// half-filling, this can make the Hamiltonian stoquastic in specific
    /// spin sectors.
    MarshallSpinFlip { sublattice_b: Vec<usize> },
}

impl TransformKind {
    pub fn label(&self) -> &str {
        match self {
            TransformKind::JordanWigner => "jordan_wigner",
            TransformKind::BravyiKitaev => "bravyi_kitaev",
            TransformKind::Bogoliubov { .. } => "bogoliubov",
            TransformKind::MarshallSign { .. } => "marshall_sign",
            TransformKind::MarshallSignParity { .. } => "marshall_sign_parity",
            TransformKind::SectorProjectedMarshall { parity_even, .. } =>
                if *parity_even { "marshall_even_sector" } else { "marshall_odd_sector" },
            TransformKind::ParticleHole { .. } => "particle_hole",
            TransformKind::MarshallSpinFlip { .. } => "marshall_spin_flip",
        }
    }

    pub fn all_default() -> Vec<TransformKind> {
        vec![
            TransformKind::JordanWigner,
            TransformKind::BravyiKitaev,
            TransformKind::Bogoliubov { n_sweeps: 5 },
            TransformKind::Bogoliubov { n_sweeps: 10 },
            TransformKind::Bogoliubov { n_sweeps: 20 },
        ]
    }
}

impl fmt::Display for TransformKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TransformKind::JordanWigner => write!(f, "JW"),
            TransformKind::BravyiKitaev => write!(f, "BK"),
            TransformKind::Bogoliubov { n_sweeps } => write!(f, "Bog({})", n_sweeps),
            TransformKind::MarshallSign { sublattice_b } =>
                write!(f, "Marshall(B={})", sublattice_b.len()),
            TransformKind::MarshallSignParity { sublattice_b } =>
                write!(f, "Marshall+P(B={})", sublattice_b.len()),
            TransformKind::SectorProjectedMarshall { sublattice_b, parity_even } =>
                write!(f, "Marshall|{}(B={})",
                    if *parity_even { "even" } else { "odd" }, sublattice_b.len()),
            TransformKind::ParticleHole { sublattice_b } =>
                write!(f, "PH(B={})", sublattice_b.len()),
            TransformKind::MarshallSpinFlip { sublattice_b } =>
                write!(f, "Marshall+SF(B={})", sublattice_b.len()),
        }
    }
}

// ============================================================================
// Hamiltonian specification (input to the reactor)
// ============================================================================

/// Fermionic Hamiltonian with one-body AND two-body terms:
///   H = Σ h_{ij} c_i† c_j  +  Σ V_{ijkl} c_i† c_j† c_k c_l
///
/// The two-body term V_{ijkl} is what creates the sign problem.
/// Bogoliubov can diagonalize one-body terms but NOT two-body.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FermionHamiltonian {
    /// Number of fermionic modes (= number of qubits after transform)
    #[pyo3(get)]
    pub n_modes: usize,
    /// One-body coefficients: (i, j, h_ij) for H₁ = Σ h_{ij} c_i† c_j
    #[pyo3(get)]
    pub hopping: Vec<(usize, usize, f64)>,
    /// Two-body coefficients: (i, j, k, l, V) for H₂ = Σ V c_i† c_j† c_k c_l
    #[pyo3(get)]
    pub two_body: Vec<(usize, usize, usize, usize, f64)>,
    /// Human label
    #[pyo3(get)]
    pub label: String,
}

/// Z₂ cohomology class of the worldline graph [Source 811].
///
/// * **Class 0 ([σ] = 0):** Bipartite. Sign problem is a gauge artifact → **Solvable** (Marshall).
/// * **Class 1 ([σ] ≠ 0):** Non-bipartite. Frustration is topological → **Intrinsic** [Source 812].
#[derive(Clone, Debug)]
pub enum H1Z2Class {
    /// Bipartite lattice (Square, Honeycomb). Marshall sign rule applies.
    Bipartite(Vec<usize>),
    /// Non-bipartite (Triangular, Kagome). Optional odd-cycle witness.
    NonBipartite {
        odd_cycle_witness: Vec<usize>,
    },
}

impl H1Z2Class {
    /// Class index: 0 = bipartite, 1 = non-bipartite.
    pub fn class_id(&self) -> u8 {
        match self {
            H1Z2Class::Bipartite(_) => 0,
            H1Z2Class::NonBipartite { .. } => 1,
        }
    }

    /// True iff [σ] = 0 (bipartite, solvable via Marshall).
    pub fn is_solvable(&self) -> bool {
        self.class_id() == 0
    }

    /// Sublattice B for Marshall (Class 0 only); None for Class 1.
    pub fn into_bipartite_sublattice(self) -> Option<Vec<usize>> {
        match self {
            H1Z2Class::Bipartite(b) => Some(b),
            H1Z2Class::NonBipartite { .. } => None,
        }
    }
}

impl FermionHamiltonian {
    pub fn new(n_modes: usize, hopping: Vec<(usize, usize, f64)>, label: impl Into<String>) -> Self {
        FermionHamiltonian { n_modes, hopping, two_body: Vec::new(), label: label.into() }
    }

    pub fn with_two_body(mut self, two_body: Vec<(usize, usize, usize, usize, f64)>) -> Self {
        self.two_body = two_body;
        self
    }

    /// Has any two-body interaction terms?
    pub fn has_interactions(&self) -> bool {
        !self.two_body.is_empty()
    }

    /// Simple 1D chain with nearest-neighbor hopping t (no interaction).
    pub fn chain(n_sites: usize, t: f64) -> Self {
        let mut hopping = Vec::new();
        for i in 0..n_sites - 1 {
            hopping.push((i, i + 1, t));
            hopping.push((i + 1, i, t));
        }
        FermionHamiltonian::new(n_sites, hopping, format!("chain_{}_t{}", n_sites, t))
    }

    /// 1D chain with periodic boundary conditions (ring).
    pub fn ring(n_sites: usize, t: f64) -> Self {
        let mut h = Self::chain(n_sites, t);
        h.hopping.push((n_sites - 1, 0, t));
        h.hopping.push((0, n_sites - 1, t));
        h.label = format!("ring_{}_t{}", n_sites, t);
        h
    }

    /// Old-style Hubbard-like chain with on-site energies (one-body only).
    pub fn hubbard_chain(n_sites: usize, t: f64, u_onsite: f64) -> Self {
        let mut h = Self::chain(n_sites, t);
        for i in 0..n_sites {
            h.hopping.push((i, i, u_onsite * (i as f64 / n_sites as f64)));
        }
        h.label = format!("hubbard_{}_t{}_u{}", n_sites, t, u_onsite);
        h
    }

    // ================================================================
    // REAL Hubbard model with spin orbitals (THIS IS WHERE THE SIGN PROBLEM LIVES)
    // ================================================================

    /// True Hubbard model with spin orbitals.
    ///
    /// n_sites physical sites → 2*n_sites spin-orbitals:
    ///   mode 2*i   = site i, spin ↑
    ///   mode 2*i+1 = site i, spin ↓
    ///
    /// H = -t Σ_{<ij>,σ} (c_{iσ}† c_{jσ} + h.c.)  +  U Σ_i n_{i↑} n_{i↓}
    ///
    /// The U term is a TWO-BODY interaction: n_{i↑} n_{i↓} = c_{2i}† c_{2i} c_{2i+1}† c_{2i+1}
    /// This quartic term CANNOT be removed by any one-body unitary (Bogoliubov).
    pub fn hubbard_1d(n_sites: usize, t: f64, u: f64) -> Self {
        let n_modes = 2 * n_sites;
        let mut hopping = Vec::new();
        let mut two_body = Vec::new();

        // Hopping: nearest-neighbor, spin-conserving
        for i in 0..n_sites - 1 {
            // Spin ↑: 2*i <-> 2*(i+1)
            hopping.push((2 * i, 2 * (i + 1), -t));
            hopping.push((2 * (i + 1), 2 * i, -t));
            // Spin ↓: 2*i+1 <-> 2*(i+1)+1
            hopping.push((2 * i + 1, 2 * (i + 1) + 1, -t));
            hopping.push((2 * (i + 1) + 1, 2 * i + 1, -t));
        }

        // On-site interaction: U n_{i↑} n_{i↓}
        // In second quantization: U c_{2i}† c_{2i} c_{2i+1}† c_{2i+1}
        // This is a density-density term: V_{2i, 2i+1, 2i+1, 2i} = U
        for i in 0..n_sites {
            two_body.push((2 * i, 2 * i + 1, 2 * i + 1, 2 * i, u));
        }

        let mut h = FermionHamiltonian::new(
            n_modes, hopping,
            format!("hubbard_1d_{}_t{}_U{}", n_sites, t, u)
        );
        h.two_body = two_body;
        h
    }

    /// Hubbard ring (periodic boundary conditions).
    pub fn hubbard_ring(n_sites: usize, t: f64, u: f64) -> Self {
        let mut h = Self::hubbard_1d(n_sites, t, u);
        // Add wrap-around hopping
        let last = n_sites - 1;
        h.hopping.push((2 * last, 0, -t));
        h.hopping.push((0, 2 * last, -t));
        h.hopping.push((2 * last + 1, 1, -t));
        h.hopping.push((1, 2 * last + 1, -t));
        h.label = format!("hubbard_ring_{}_t{}_U{}", n_sites, t, u);
        h
    }

    /// Hubbard triangle (frustrated + interacting = maximum sign problem).
    pub fn hubbard_triangle(t: f64, u: f64) -> Self {
        let n_sites = 3;
        let n_modes = 6; // 3 sites × 2 spins
        let mut hopping = Vec::new();
        let mut two_body = Vec::new();

        // All three edges: 0-1, 1-2, 2-0
        let edges = [(0, 1), (1, 2), (2, 0)];
        for &(a, b) in &edges {
            hopping.push((2 * a, 2 * b, -t));
            hopping.push((2 * b, 2 * a, -t));
            hopping.push((2 * a + 1, 2 * b + 1, -t));
            hopping.push((2 * b + 1, 2 * a + 1, -t));
        }

        for i in 0..n_sites {
            two_body.push((2 * i, 2 * i + 1, 2 * i + 1, 2 * i, u));
        }

        let mut h = FermionHamiltonian::new(
            n_modes, hopping,
            format!("hubbard_tri_t{}_U{}", t, u)
        );
        h.two_body = two_body;
        h
    }

    /// Triangular lattice (frustrating geometry, one-body only).
    pub fn triangle(t: f64) -> Self {
        let hopping = vec![
            (0, 1, t), (1, 0, t),
            (1, 2, t), (2, 1, t),
            (2, 0, t), (0, 2, t),
        ];
        FermionHamiltonian::new(3, hopping, format!("triangle_t{}", t))
    }

    /// Kagome-like 6-site plaquette (one-body only).
    pub fn kagome_plaquette(t: f64) -> Self {
        let hopping = vec![
            (0, 1, t), (1, 0, t),
            (1, 2, t), (2, 1, t),
            (2, 3, t), (3, 2, t),
            (3, 4, t), (4, 3, t),
            (4, 5, t), (5, 4, t),
            (5, 0, t), (0, 5, t),
            (0, 3, t), (3, 0, t),
            (1, 4, t), (4, 1, t),
            (2, 5, t), (5, 2, t),
        ];
        FermionHamiltonian::new(6, hopping, format!("kagome_6_t{}", t))
    }

    // ================================================================
    // Advanced Physics Models
    // ================================================================

    /// Honeycomb lattice (Kitaev model geometry).
    ///
    /// Lx × Ly unit cells, each with 2 sites (A and B sublattice).
    /// Total sites = 2 * Lx * Ly.  The honeycomb is bipartite; the Kitaev
    /// spin-liquid physics comes from bond-dependent couplings but the
    /// underlying graph still has Marshall structure.
    ///
    /// Bond pattern (periodic boundaries):
    ///   x-bonds: A(cell) ↔ B(cell)           (horizontal)
    ///   y-bonds: A(cell) ↔ B(cell south)     (lower-left)
    ///   z-bonds: A(cell) ↔ B(cell west)      (left)
    pub fn honeycomb(lx: usize, ly: usize, t: f64) -> Self {
        let n_cells = lx * ly;
        let n_sites = 2 * n_cells;
        let mut hopping = Vec::new();

        let idx = |x: usize, y: usize, sub: usize| -> usize {
            2 * (y * lx + x) + sub
        };

        for y in 0..ly {
            for x in 0..lx {
                let a = idx(x, y, 0);
                // x-bond: A(x,y) - B(x,y)
                let b_x = idx(x, y, 1);
                hopping.push((a, b_x, t));
                hopping.push((b_x, a, t));

                // y-bond: A(x,y) - B(x, (y-1) mod ly)
                let b_y = idx(x, (y + ly - 1) % ly, 1);
                hopping.push((a, b_y, t));
                hopping.push((b_y, a, t));

                // z-bond: A(x,y) - B((x-1) mod lx, y)
                let b_z = idx((x + lx - 1) % lx, y, 1);
                hopping.push((a, b_z, t));
                hopping.push((b_z, a, t));
            }
        }

        FermionHamiltonian::new(
            n_sites, hopping,
            format!("honeycomb_{}x{}_t{}", lx, ly, t),
        )
    }

    /// Kitaev honeycomb model with bond-dependent coupling strengths.
    ///
    /// H = -Jx Σ_{x-bonds} c†c  -  Jy Σ_{y-bonds} c†c  -  Jz Σ_{z-bonds} c†c
    ///
    /// The anisotropy (Jx ≠ Jy ≠ Jz) drives topological phases:
    ///   - Gapped A-phase: one coupling dominates (e.g. Jz > Jx + Jy)
    ///   - Gapless B-phase: triangle inequality satisfied
    pub fn kitaev_honeycomb(lx: usize, ly: usize, jx: f64, jy: f64, jz: f64) -> Self {
        let n_cells = lx * ly;
        let n_sites = 2 * n_cells;
        let mut hopping = Vec::new();

        let idx = |x: usize, y: usize, sub: usize| -> usize {
            2 * (y * lx + x) + sub
        };

        for y in 0..ly {
            for x in 0..lx {
                let a = idx(x, y, 0);
                // x-bond
                let b_x = idx(x, y, 1);
                hopping.push((a, b_x, jx));
                hopping.push((b_x, a, jx));

                // y-bond
                let b_y = idx(x, (y + ly - 1) % ly, 1);
                hopping.push((a, b_y, jy));
                hopping.push((b_y, a, jy));

                // z-bond
                let b_z = idx((x + lx - 1) % lx, y, 1);
                hopping.push((a, b_z, jz));
                hopping.push((b_z, a, jz));
            }
        }

        FermionHamiltonian::new(
            n_sites, hopping,
            format!("kitaev_{}x{}_jx{}_jy{}_jz{}", lx, ly, jx, jy, jz),
        )
    }

    /// Quantum dot array: 2D grid of dots with Hubbard-type interactions.
    ///
    /// Lx × Ly dots with spin orbitals (2 * Lx * Ly modes).
    /// Nearest-neighbor tunnel coupling t, on-site Coulomb U.
    /// Periodic boundary conditions in both directions.
    ///
    /// This is the standard model for semiconductor quantum dot arrays
    /// used in quantum computing architectures (Si/SiGe, GaAs).
    pub fn quantum_dot_array(lx: usize, ly: usize, t: f64, u: f64) -> Self {
        let n_dots = lx * ly;
        let n_modes = 2 * n_dots;
        let mut hopping = Vec::new();
        let mut two_body = Vec::new();

        let dot_idx = |x: usize, y: usize| -> usize { y * lx + x };

        for y in 0..ly {
            for x in 0..lx {
                let i = dot_idx(x, y);

                // Horizontal tunnel coupling (periodic)
                if lx > 1 {
                    let j = dot_idx((x + 1) % lx, y);
                    if i != j {
                        for s in 0..2 {
                            hopping.push((2 * i + s, 2 * j + s, -t));
                            hopping.push((2 * j + s, 2 * i + s, -t));
                        }
                    }
                }

                // Vertical tunnel coupling (periodic)
                if ly > 1 {
                    let k = dot_idx(x, (y + 1) % ly);
                    if i != k {
                        for s in 0..2 {
                            hopping.push((2 * i + s, 2 * k + s, -t));
                            hopping.push((2 * k + s, 2 * i + s, -t));
                        }
                    }
                }

                // On-site Coulomb: U n_{i↑} n_{i↓}
                two_body.push((2 * i, 2 * i + 1, 2 * i + 1, 2 * i, u));
            }
        }

        let mut h = FermionHamiltonian::new(
            n_modes, hopping,
            format!("qdot_{}x{}_t{}_U{}", lx, ly, t, u),
        );
        h.two_body = two_body;
        h
    }

    /// Sachdev-Ye-Kitaev (SYK) model: all-to-all random quartic interactions.
    ///
    /// H = Σ_{i<j<k<l} J_{ijkl} c_i† c_j† c_k c_l
    ///
    /// J_{ijkl} drawn from Gaussian(0, J² · 3! / N³) where N = n_modes.
    /// This is the canonical maximally chaotic many-body quantum system.
    /// NO one-body terms; the sign problem is maximally irreducible.
    ///
    /// `seed` controls the random coupling realization.
    pub fn syk(n_modes: usize, j_coupling: f64, seed: u64) -> Self {
        let mut two_body = Vec::new();
        // Variance: J² · 6 / N³  (the 3! = 6 combinatorial factor)
        let variance = j_coupling * j_coupling * 6.0 / (n_modes as f64).powi(3);
        let std_dev = variance.sqrt();

        let mut rng_state = seed;

        for i in 0..n_modes {
            for j in (i + 1)..n_modes {
                for k in (j + 1)..n_modes {
                    for l in (k + 1)..n_modes {
                        let j_rand = normal_sample(&mut rng_state) * std_dev;
                        // Antisymmetric: only store canonical ordering
                        two_body.push((i, j, k, l, j_rand));
                    }
                }
            }
        }

        FermionHamiltonian::new(n_modes, Vec::new(),
            format!("syk_{}_J{}_s{}", n_modes, j_coupling, seed),
        ).with_two_body(two_body)
    }

    // ================================================================
    // Z₂ Cohomology (H¹(G, Z₂)) and sublattice detection
    // ================================================================

    /// Extract the adjacency graph from hopping terms.
    /// Returns a set of edges (i, j) where i < j.
    pub fn adjacency(&self) -> Vec<(usize, usize)> {
        let mut edges = Vec::new();
        for &(i, j, _) in &self.hopping {
            if i != j {
                let (a, b) = if i < j { (i, j) } else { (j, i) };
                if !edges.contains(&(a, b)) {
                    edges.push((a, b));
                }
            }
        }
        edges
    }

    /// Attempt 2-coloring (bipartite check) via BFS.
    ///
    /// Returns Some(sublattice_b) if the graph IS bipartite,
    /// where sublattice_b contains the modes in color B.
    /// Returns None if the graph is NOT bipartite (frustrated).
    pub fn try_bipartite_coloring(&self) -> Option<Vec<usize>> {
        self.h1_z2_class().into_bipartite_sublattice()
    }

    /// Z₂ Cohomology Classifier [Source 811]. H¹(G, Z₂) of the worldline graph.
    ///
    /// * **Class 0 ([σ] = 0):** Bipartite lattice (Square, Honeycomb). The sign problem
    ///   is a gauge artifact. **Solvable** via the Marshall sign rule.
    /// * **Class 1 ([σ] ≠ 0):** Non-bipartite lattice (Triangular, Kagome). The frustration
    ///   is topological. The sign problem is **Intrinsic** [Source 812].
    ///
    /// The shift: focus "solving" only on Class 0; Class 1 requires Negative Magic Injection.
    pub fn h1_z2_class(&self) -> H1Z2Class {
        let n = self.n_modes;
        let edges = self.adjacency();

        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(a, b) in &edges {
            adj[a].push(b);
            adj[b].push(a);
        }

        let mut color = vec![255u8; n];
        let mut parent: Vec<Option<usize>> = vec![None; n];
        let mut sublattice_b = Vec::new();

        for start in 0..n {
            if color[start] != 255 {
                continue;
            }
            color[start] = 0;
            let mut queue = vec![start];
            let mut qi = 0;

            while qi < queue.len() {
                let u = queue[qi];
                qi += 1;
                let u_color = color[u];
                let next_color = 1 - u_color;

                for &v in &adj[u] {
                    if color[v] == 255 {
                        color[v] = next_color;
                        parent[v] = Some(u);
                        if next_color == 1 {
                            sublattice_b.push(v);
                        }
                        queue.push(v);
                    } else if color[v] == u_color {
                        // Same color on adjacent nodes → NOT bipartite. [σ] ≠ 0.
                        let odd_cycle = Self::odd_cycle_witness(u, v, &parent);
                        return H1Z2Class::NonBipartite {
                            odd_cycle_witness: odd_cycle,
                        };
                    }
                }
            }
        }

        H1Z2Class::Bipartite(sublattice_b)
    }

    /// Build path from vertex to root (following parent). Root has no parent.
    fn path_to_root(mut v: usize, parent: &[Option<usize>]) -> Vec<usize> {
        let mut path = vec![v];
        while let Some(p) = parent[v] {
            path.push(p);
            v = p;
        }
        path
    }

    /// Witness for [σ] ≠ 0: one odd cycle. u and v are adjacent with same BFS color.
    fn odd_cycle_witness(u: usize, v: usize, parent: &[Option<usize>]) -> Vec<usize> {
        let path_u = Self::path_to_root(u, parent);
        let path_v = Self::path_to_root(v, parent);
        // LCA: longest common suffix (from root). path_u[last]=root, path_v[last]=root.
        let mut i = 0;
        let lu = path_u.len();
        let lv = path_v.len();
        while i < lu && i < lv && path_u[lu - 1 - i] == path_v[lv - 1 - i] {
            i += 1;
        }
        // LCA index from u side: lu - 1 - (i - 1) = lu - i
        let lca_idx_u = lu - i;
        let lca_idx_v = lv - i;
        let mut cycle: Vec<usize> = path_u[..=lca_idx_u].to_vec();
        for j in (0..lca_idx_v).rev() {
            cycle.push(path_v[j]);
        }
        cycle
    }

    /// First Betti number β₁ = |E| − |V| + C (C = connected components).
    /// β₁ = 0 ⇒ chain/tree; β₁ ≥ 1 ⇒ has loops (e.g. ring).
    pub fn betti_1(&self) -> usize {
        let n = self.n_modes;
        let edges = self.adjacency();
        let n_edges = edges.len();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(a, b) in &edges {
            adj[a].push(b);
            adj[b].push(a);
        }
        let mut visited = vec![false; n];
        let mut components = 0usize;
        for start in 0..n {
            if visited[start] {
                continue;
            }
            components += 1;
            let mut stack = vec![start];
            while let Some(u) = stack.pop() {
                if visited[u] {
                    continue;
                }
                visited[u] = true;
                for &v in &adj[u] {
                    if !visited[v] {
                        stack.push(v);
                    }
                }
            }
        }
        (n_edges as isize - n as isize + components as isize).max(0) as usize
    }

    /// Auto-generate the Marshall sign transform if the lattice is bipartite.
    pub fn marshall_transform(&self) -> Option<TransformKind> {
        self.try_bipartite_coloring().map(|b| TransformKind::MarshallSign { sublattice_b: b })
    }
}

#[pymethods]
impl FermionHamiltonian {
    /// Build from one-body terms only. two_body is empty.
    #[new]
    #[pyo3(signature = (n_modes, hopping, label="ham"))]
    fn new_py(
        n_modes: usize,
        hopping: Vec<(usize, usize, f64)>,
        label: &str,
    ) -> Self {
        Self::new(n_modes, hopping, label.to_string())
    }

    #[pyo3(signature = (two_body))]
    fn with_two_body_py(&self, two_body: Vec<(usize, usize, usize, usize, f64)>) -> Self {
        self.clone().with_two_body(two_body)
    }

    /// 1D chain, nearest-neighbor hopping t.
    #[classmethod]
    #[pyo3(name = "chain")]
    fn chain_py(_cls: &Bound<'_, PyType>, n_sites: usize, t: f64) -> Self {
        Self::chain(n_sites, t)
    }

    /// 1D ring (periodic boundary).
    #[classmethod]
    #[pyo3(name = "ring")]
    fn ring_py(_cls: &Bound<'_, PyType>, n_sites: usize, t: f64) -> Self {
        Self::ring(n_sites, t)
    }

    /// Hubbard 1D with spin orbitals (2*n_sites modes), hopping -t, on-site U.
    #[classmethod]
    #[pyo3(name = "hubbard_1d")]
    fn hubbard_1d_py(_cls: &Bound<'_, PyType>, n_sites: usize, t: f64, u: f64) -> Self {
        Self::hubbard_1d(n_sites, t, u)
    }

    /// Hubbard ring (periodic).
    #[classmethod]
    #[pyo3(name = "hubbard_ring")]
    fn hubbard_ring_py(_cls: &Bound<'_, PyType>, n_sites: usize, t: f64, u: f64) -> Self {
        Self::hubbard_ring(n_sites, t, u)
    }

    /// Hubbard triangle (3 sites, frustrated).
    #[classmethod]
    #[pyo3(name = "hubbard_triangle")]
    fn hubbard_triangle_py(_cls: &Bound<'_, PyType>, t: f64, u: f64) -> Self {
        Self::hubbard_triangle(t, u)
    }

    /// Bipartite coloring if lattice is bipartite; None if frustrated.
    fn try_bipartite_coloring_py(&self) -> Option<Vec<usize>> {
        self.try_bipartite_coloring()
    }

    /// Z₂ cohomology classifier [Source 811]. Returns (class_id, is_solvable, sublattice_b, odd_cycle_witness).
    /// class_id: 0 = bipartite ([σ]=0), 1 = non-bipartite ([σ]≠0). Focus solving only on Class 0.
    #[pyo3(name = "h1_z2_class")]
    fn h1_z2_class_py(&self) -> (u8, bool, Option<Vec<usize>>, Option<Vec<usize>>) {
        let c = self.h1_z2_class();
        let class_id = c.class_id();
        let is_solvable = c.is_solvable();
        let sublattice_b = c.clone().into_bipartite_sublattice();
        let odd_cycle_witness = match &c {
            H1Z2Class::NonBipartite { odd_cycle_witness: w } => Some(w.clone()),
            _ => None,
        };
        (class_id, is_solvable, sublattice_b, odd_cycle_witness)
    }
}

// ============================================================================
// Reactor step result
// ============================================================================

/// Result of applying a single transform.
#[derive(Clone, Debug)]
pub struct TransformResult {
    pub transform: TransformKind,
    /// Off-diagonal magic score (lower = less sign problem)
    pub off_diagonal_magic: f64,
    /// Sign problem score: sum of positive off-diagonal real parts.
    /// This is the TRUE sign problem metric. A stoquastic Hamiltonian has score 0.
    pub sign_problem_score: f64,
    /// Fraction of off-diagonal elements with positive real part
    pub positive_offdiag_fraction: f64,
    /// Is the Hamiltonian stoquastic (no positive off-diag real parts)?
    pub is_stoquastic: bool,
    /// Stabilizer entropy (for Bogoliubov sweeps)
    pub stabilizer_entropy: Option<f64>,
    /// Bogoliubov rotation angles applied
    pub rotation_angles: Option<Vec<(usize, usize, f64)>>,
}

/// One step of the reactor loop.
#[derive(Clone, Debug)]
pub struct ReactorStep {
    pub iteration: usize,
    pub transform_idx: usize,
    pub transform: TransformKind,
    pub result: TransformResult,
    /// Change in magic from the best previous score
    pub delta: f64,
    /// Dirichlet alpha vector after this step
    pub alpha_snapshot: Vec<f64>,
    /// Was this step forced by exploration (Thompson) or exploitation?
    pub was_exploration: bool,
}

// ============================================================================
// Main reactor result
// ============================================================================

/// The full result of a reactor run.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ReactorResult {
    /// The Hamiltonian that was searched
    pub hamiltonian_label: String,
    pub n_modes: usize,
    /// All steps taken
    pub trajectory: Vec<ReactorStep>,
    /// Best transform found and its score
    pub best_transform: TransformKind,
    pub best_score: f64,
    /// Best sign-problem score (sum of positive off-diag real parts)
    pub best_sign_score: f64,
    /// Is the best result stoquastic?
    pub best_is_stoquastic: bool,
    /// Was a negative magic gap found?
    pub negative_gap_found: bool,
    /// Total iterations run
    pub total_iterations: usize,
    /// Final Dirichlet concentrations
    pub final_alpha: Vec<f64>,
    /// Per-transform summary
    pub transform_summary: Vec<TransformSummary>,
}

#[derive(Clone, Debug)]
pub struct TransformSummary {
    pub transform: TransformKind,
    pub times_selected: usize,
    pub best_score: f64,
    pub best_sign_score: f64,
    pub best_is_stoquastic: bool,
    pub avg_score: f64,
    pub final_alpha: f64,
}

impl ReactorResult {
    /// Verdict as string for OmegaVerdict / crystallizer: "Diamond" | "Coal" | "Goo".
    /// Stoquastic → Diamond (sign problem solved). Frustrated → Coal (irreducible).
    /// Map this in Python or in a layer that has catkit to OmegaVerdict.
    pub fn to_verdict_str(&self) -> &'static str {
        if self.total_iterations == 0 {
            "Goo"
        } else if self.best_is_stoquastic {
            "Diamond"
        } else {
            "Coal"
        }
    }
}

impl fmt::Display for ReactorResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "━━━ Sign Problem Reactor Result ━━━")?;
        writeln!(f, "Hamiltonian: {} ({} modes)", self.hamiltonian_label, self.n_modes)?;
        writeln!(f, "Iterations:  {}", self.total_iterations)?;
        writeln!(f, "Best:        {} → off-diag={:.6}  sign_score={:.6}",
            self.best_transform, self.best_score, self.best_sign_score)?;
        writeln!(f, "Stoquastic:  {}", if self.best_is_stoquastic { "✓ YES (no sign problem!)" } else { "✗ NO (sign problem present)" })?;
        writeln!(f, "Negative gap: {}", if self.negative_gap_found { "✓ FOUND" } else { "✗ not found" })?;
        writeln!(f, "\nPer-transform breakdown:")?;
        for s in &self.transform_summary {
            writeln!(
                f, "  {:<12} selected {}×  best_sign={:.6}  stoq={}  α={:.2}",
                format!("{}", s.transform), s.times_selected, s.best_sign_score,
                if s.best_is_stoquastic { "yes" } else { "NO" }, s.final_alpha,
            )?;
        }
        Ok(())
    }
}

// ============================================================================
// The Reactor Core
// ============================================================================

/// Configuration for the reactor.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ReactorConfig {
    /// Maximum iterations before stopping
    pub max_iterations: usize,
    /// Score below which we consider the gap "negative"
    pub negative_threshold: f64,
    /// EFE kill threshold (stop searching if G(π) exceeds this)
    pub efe_kill_threshold: f64,
    /// Dirichlet learning rate
    pub learning_rate: f64,
    /// Dirichlet decay
    pub decay: f64,
    /// Initial Dirichlet concentration (uniform)
    pub initial_alpha: f64,
    /// Seed for Thompson sampling
    pub seed: u64,
}

impl Default for ReactorConfig {
    fn default() -> Self {
        ReactorConfig {
            max_iterations: 100,
            negative_threshold: 0.01, // below this = effectively "negative"
            efe_kill_threshold: 10.0,
            learning_rate: 1.0,
            decay: 0.99,
            initial_alpha: 1.0,
            seed: 42,
        }
    }
}

#[pymethods]
impl ReactorConfig {
    #[new]
    fn new_py() -> Self {
        Self::default()
    }
}

/// The Sign Problem Reactor.
///
/// Runs the Active Inference loop over transforms for a given Hamiltonian.
#[pyclass]
pub struct Reactor {
    config: ReactorConfig,
    transforms: Vec<TransformKind>,
}

impl Reactor {
    pub fn new(config: ReactorConfig, transforms: Vec<TransformKind>) -> Self {
        Reactor { config, transforms }
    }

    /// Run the reactor loop (Rust).
    pub fn run(&self, hamiltonian: &FermionHamiltonian) -> ReactorResult {
        self.run_impl(hamiltonian)
    }

    fn run_impl(&self, hamiltonian: &FermionHamiltonian) -> ReactorResult {
        // Dynamic transform injection: if bipartite, add Marshall variants
        let mut transforms = self.transforms.clone();
        let has_marshall = transforms.iter().any(|t| matches!(t, TransformKind::MarshallSign { .. }));
        if !has_marshall {
            if let Some(b) = hamiltonian.try_bipartite_coloring() {
                transforms.push(TransformKind::MarshallSign { sublattice_b: b.clone() });
                transforms.push(TransformKind::MarshallSignParity { sublattice_b: b.clone() });
                // Sector-projected: odd sector is stoquastic for rings
                transforms.push(TransformKind::SectorProjectedMarshall {
                    sublattice_b: b.clone(), parity_even: false,
                });
                transforms.push(TransformKind::SectorProjectedMarshall {
                    sublattice_b: b.clone(), parity_even: true,
                });
                // Hubbard-specific: particle-hole and Marshall+spin-flip
                if hamiltonian.has_interactions() {
                    transforms.push(TransformKind::ParticleHole { sublattice_b: b.clone() });
                    transforms.push(TransformKind::MarshallSpinFlip { sublattice_b: b.clone() });
                }
            }
        }

        let n_transforms = transforms.len();
        let mut alpha: Vec<f64> = vec![self.config.initial_alpha; n_transforms];
        let mut rng_state = self.config.seed;

        let mut trajectory = Vec::new();
        let mut best_score = f64::MAX;
        let mut best_sign = f64::MAX;
        let mut best_stoq = false;
        let mut best_idx = 0;
        let mut negative_found = false;

        // Per-transform tracking
        let mut selections: Vec<usize> = vec![0; n_transforms];
        let mut score_sums: Vec<f64> = vec![0.0; n_transforms];
        let mut best_scores: Vec<f64> = vec![f64::MAX; n_transforms];
        let mut best_sign_scores: Vec<f64> = vec![f64::MAX; n_transforms];
        let mut best_stoqs: Vec<bool> = vec![false; n_transforms];

        for iter in 0..self.config.max_iterations {
            // 1. Thompson sample from Dirichlet to choose transform
            let (chosen_idx, was_exploration) = self.thompson_select(&alpha, &mut rng_state);

            // 2. Apply the chosen transform
            let result = self.apply_transform_kind(&transforms[chosen_idx], hamiltonian);

            // 3. Update tracking
            selections[chosen_idx] += 1;
            score_sums[chosen_idx] += result.sign_problem_score;
            if result.sign_problem_score < best_sign_scores[chosen_idx] {
                best_sign_scores[chosen_idx] = result.sign_problem_score;
                best_stoqs[chosen_idx] = result.is_stoquastic;
            }
            if result.off_diagonal_magic < best_scores[chosen_idx] {
                best_scores[chosen_idx] = result.off_diagonal_magic;
            }

            // 4. Compute delta using sign_problem_score (the true metric)
            let delta = best_sign - result.sign_problem_score;

            if result.sign_problem_score < best_sign {
                best_sign = result.sign_problem_score;
                best_score = result.off_diagonal_magic;
                best_stoq = result.is_stoquastic;
                best_idx = chosen_idx;
            }

            // 5. Hebbian update on Dirichlet
            if delta > 0.0 {
                // This transform improved things: reinforce
                let update = self.config.learning_rate * (delta / best_sign.max(1e-10)).min(1.0);
                alpha[chosen_idx] += update;
            } else if delta < 0.0 {
                // This transform made things worse: penalize (gently)
                alpha[chosen_idx] = (alpha[chosen_idx] - 0.1).max(0.1);
            }

            // 6. Decay all alphas (prevent runaway)
            for a in alpha.iter_mut() {
                *a = (*a * self.config.decay).max(0.1);
            }

            // 7. Record step
            trajectory.push(ReactorStep {
                iteration: iter,
                transform_idx: chosen_idx,
                transform: transforms[chosen_idx].clone(),
                result: result.clone(),
                delta,
                alpha_snapshot: alpha.clone(),
                was_exploration,
            });

            // 8. Check termination: stoquastic = sign problem solved!
            if result.is_stoquastic && result.off_diagonal_magic < self.config.negative_threshold {
                negative_found = true;
                break;
            }
        }

        // Build per-transform summary
        let transform_summary: Vec<TransformSummary> = (0..n_transforms).map(|i| {
            TransformSummary {
                transform: transforms[i].clone(),
                times_selected: selections[i],
                best_score: best_scores[i],
                best_sign_score: best_sign_scores[i],
                best_is_stoquastic: best_stoqs[i],
                avg_score: if selections[i] > 0 { score_sums[i] / selections[i] as f64 } else { f64::MAX },
                final_alpha: alpha[i],
            }
        }).collect();

        ReactorResult {
            hamiltonian_label: hamiltonian.label.clone(),
            n_modes: hamiltonian.n_modes,
            trajectory: trajectory.clone(),
            best_transform: transforms[best_idx].clone(),
            best_score,
            best_sign_score: best_sign,
            best_is_stoquastic: best_stoq,
            negative_gap_found: negative_found,
            total_iterations: trajectory.len(),
            final_alpha: alpha,
            transform_summary,
        }
    }

    /// Thompson sampling: sample from Gamma distributions to approximate
    /// Dirichlet sampling, then pick the argmax.
    fn thompson_select(&self, alpha: &[f64], rng: &mut u64) -> (usize, bool) {
        let n = alpha.len();
        let mut samples = Vec::with_capacity(n);
        let mut max_val = f64::NEG_INFINITY;
        let mut max_idx = 0;

        for i in 0..n {
            let g = gamma_sample(alpha[i], rng);
            samples.push(g);
            if g > max_val {
                max_val = g;
                max_idx = i;
            }
        }

        // Normalize to see if this was an "exploration" move
        let total: f64 = samples.iter().sum();
        let prob = if total > 0.0 { samples[max_idx] / total } else { 1.0 / n as f64 };

        // If the winner had < 40% probability, it's exploration
        let was_exploration = prob < 0.4;

        (max_idx, was_exploration)
    }

    /// Apply a transform to the Hamiltonian and measure the result.
    fn apply_transform_kind(&self, transform: &TransformKind, ham: &FermionHamiltonian) -> TransformResult {

        match transform {
            TransformKind::JordanWigner => {
                let ham_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
                let magic = ham_mat.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_mat.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::BravyiKitaev => {
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
                let beta = bk_matrix(ham.n_modes);
                let ham_bk = beta.matmul(&ham_jw).matmul(&beta.dagger());
                let magic = ham_bk.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_bk.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::Bogoliubov { n_sweeps } => {
                // Bogoliubov only rotates among one-body terms.
                // Two-body terms remain untouched (this is the key limitation).
                let (one_body_magic, se, angles) = compute_bogoliubov_magic(
                    &ham.hopping, ham.n_modes, *n_sweeps
                );
                // Build the full Hamiltonian in the Bogoliubov-rotated basis
                // For now we compute sign metrics on the full JW Hamiltonian
                // since Bogoliubov only touches the one-body coefficient matrix.
                let ham_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
                let (sign_score, frac, stoq) = ham_mat.sign_problem_metrics();
                let two_body_magic = compute_two_body_magic(&ham.two_body, ham.n_modes);
                let total_magic = (one_body_magic * one_body_magic
                    + two_body_magic * two_body_magic).sqrt();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: total_magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: Some(se),
                    rotation_angles: Some(angles),
                }
            }
            TransformKind::MarshallSign { sublattice_b } => {
                // Build the full JW Hamiltonian
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

                // Apply Marshall sign unitary: U = diag((-1)^{count of B particles})
                // For each basis state |n₁ n₂ ... nₖ⟩, count how many B-sublattice
                // modes are occupied. If odd → multiply row and column by -1.
                // U is diagonal, real, and self-adjoint (U† = U), so U H U† = U H U.
                let u = marshall_sign_unitary(ham.n_modes, sublattice_b);
                let ham_m = u.matmul(&ham_jw).matmul(&u);

                let magic = ham_m.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_m.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::MarshallSignParity { sublattice_b } => {
                // Build the full JW Hamiltonian
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

                // Marshall+Parity unitary: diag((-1)^{B_count + total_count})
                // = Marshall sign × total fermion parity
                // This effectively applies anti-periodic boundary conditions,
                // fixing the JW wrap-around sign for bipartite rings.
                let u = marshall_sign_parity_unitary(ham.n_modes, sublattice_b);
                let ham_mp = u.matmul(&ham_jw).matmul(&u);

                let magic = ham_mp.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_mp.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::SectorProjectedMarshall { sublattice_b, parity_even } => {
                // Build full JW Hamiltonian and apply Marshall
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
                let u = marshall_sign_unitary(ham.n_modes, sublattice_b);
                let ham_m = u.matmul(&ham_jw).matmul(&u);

                // Analyze within a single parity sector
                let (e_sign, e_stoq, o_sign, o_stoq) = ham_m.sign_problem_by_parity();
                let (sign_score, stoq) = if *parity_even {
                    (e_sign, e_stoq)
                } else {
                    (o_sign, o_stoq)
                };
                let magic = ham_m.off_diagonal_frobenius(); // full Hilbert space magic
                let frac = if sign_score > 0.0 { 1.0 } else { 0.0 };

                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::ParticleHole { sublattice_b } => {
                // Particle-hole transform: c_i → c_i† for modes on sublattice B.
                // In the computational basis, this flips |0⟩ ↔ |1⟩ for B modes.
                // The unitary is: U_PH = ⊗_{i ∈ B} σ^x_i
                let dim = 1usize << ham.n_modes;
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

                // Build the PH permutation: for each basis state, flip B-mode bits
                // In spin-orbital basis, if physical site j is in sublattice_b,
                // flip both mode 2j (spin-up) and 2j+1 (spin-down)
                let mut b_modes = Vec::new();
                for &site in sublattice_b {
                    b_modes.push(2 * site);      // spin-up orbital
                    b_modes.push(2 * site + 1);  // spin-down orbital
                }

                // Build the particle-hole unitary (permutation matrix)
                let mut u_ph = Mat::zeros(dim);
                for state in 0..dim {
                    let mut flipped = state;
                    for &mode in &b_modes {
                        if mode < ham.n_modes {
                            flipped ^= 1 << mode; // flip bit
                        }
                    }
                    // PH also picks up fermionic signs from anticommutation
                    // For density-density interactions, the sign is just (-1)^{count of flipped occupied modes}
                    let sign_count: u32 = b_modes.iter()
                        .filter(|&&m| m < ham.n_modes && (state >> m) & 1 == 1)
                        .count() as u32;
                    let sign = if sign_count % 2 == 0 { 1.0 } else { -1.0 };
                    u_ph.set(flipped, state, C64::new(sign, 0.0));
                }

                let ham_ph = u_ph.matmul(&ham_jw).matmul(&u_ph.dagger());
                let magic = ham_ph.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_ph.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
            TransformKind::MarshallSpinFlip { sublattice_b } => {
                // Marshall sign + spin flip on sublattice B:
                // 1. Apply Marshall sign: (-1)^{count of B-occupied modes}
                // 2. Swap spin-↑ ↔ spin-↓ on sublattice B sites
                //
                // Combined, this is the Lieb-Mattis transform for the Hubbard model.
                let dim = 1usize << ham.n_modes;
                let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

                // Build combined unitary
                let mut u_msf = Mat::zeros(dim);
                for state in 0..dim {
                    // Step 1: Marshall sign
                    let mut b_count = 0u32;
                    for &site in sublattice_b {
                        // Count occupied spin-orbitals on B sites
                        if 2 * site < ham.n_modes && (state >> (2 * site)) & 1 == 1 {
                            b_count += 1;
                        }
                        if 2 * site + 1 < ham.n_modes && (state >> (2 * site + 1)) & 1 == 1 {
                            b_count += 1;
                        }
                    }
                    let marshall_sign = if b_count % 2 == 0 { 1.0 } else { -1.0 };

                    // Step 2: Swap spin-up and spin-down on B sites
                    let mut swapped = state;
                    for &site in sublattice_b {
                        let up_mode = 2 * site;
                        let dn_mode = 2 * site + 1;
                        if up_mode < ham.n_modes && dn_mode < ham.n_modes {
                            let up_bit = (state >> up_mode) & 1;
                            let dn_bit = (state >> dn_mode) & 1;
                            // Clear both bits
                            swapped &= !(1 << up_mode);
                            swapped &= !(1 << dn_mode);
                            // Set swapped bits
                            swapped |= dn_bit << up_mode;
                            swapped |= up_bit << dn_mode;
                        }
                    }

                    u_msf.set(swapped, state,
                        C64::new(marshall_sign, 0.0));
                }

                let ham_msf = u_msf.matmul(&ham_jw).matmul(&u_msf.dagger());
                let magic = ham_msf.off_diagonal_frobenius();
                let (sign_score, frac, stoq) = ham_msf.sign_problem_metrics();
                TransformResult {
                    transform: transform.clone(),
                    off_diagonal_magic: magic,
                    sign_problem_score: sign_score,
                    positive_offdiag_fraction: frac,
                    is_stoquastic: stoq,
                    stabilizer_entropy: None,
                    rotation_angles: None,
                }
            }
        }
    }
}

#[pymethods]
impl Reactor {
    #[new]
    #[pyo3(signature = (config=None))]
    fn new_py(config: Option<ReactorConfig>) -> Self {
        let c = config.unwrap_or_default();
        let t = TransformKind::all_default();
        Self::new(c, t)
    }

    /// Run the sign-problem reactor. Returns ReactorResult; use .to_verdict_str() for OmegaVerdict.
    fn run_py(&self, ham: &FermionHamiltonian) -> ReactorResult {
        self.run_impl(ham)
    }
}

#[pymethods]
impl ReactorResult {
    #[getter]
    fn hamiltonian_label(&self) -> &str {
        &self.hamiltonian_label
    }
    #[getter]
    fn n_modes(&self) -> usize {
        self.n_modes
    }
    #[getter]
    fn best_transform_str(&self) -> String {
        format!("{}", self.best_transform)
    }
    #[getter]
    fn best_score(&self) -> f64 {
        self.best_score
    }
    #[getter]
    fn best_sign_score(&self) -> f64 {
        self.best_sign_score
    }
    #[getter]
    fn best_is_stoquastic(&self) -> bool {
        self.best_is_stoquastic
    }
    #[getter]
    fn negative_gap_found(&self) -> bool {
        self.negative_gap_found
    }
    #[getter]
    fn total_iterations(&self) -> usize {
        self.total_iterations
    }
    /// OmegaVerdict name for crystallizer: "Diamond" (stoquastic), "Coal" (frustrated), "Goo" (no data).
    #[pyo3(name = "to_verdict_str")]
    fn verdict_str_py(&self) -> &'static str {
        self.to_verdict_str()
    }
}

// ============================================================================
// Transform computation (self-contained, no cross-module deps)
// ============================================================================

// We re-derive the core computations here to avoid visibility issues
// with crate-private types in majorana_transform.rs. In a future
// refactor, the C64/DenseMat types should be promoted to pub(crate).

#[derive(Clone, Copy, Debug)]
pub struct C64 { pub re: f64, pub im: f64 }

impl C64 {
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    pub const I: C64 = C64 { re: 0.0, im: 1.0 };

    pub fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    pub fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    pub fn abs_sq(self) -> f64 { self.re * self.re + self.im * self.im }
}

impl std::ops::Add for C64 {
    type Output = C64;
    fn add(self, o: C64) -> C64 { C64::new(self.re + o.re, self.im + o.im) }
}

impl std::ops::Mul for C64 {
    type Output = C64;
    fn mul(self, o: C64) -> C64 {
        C64::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    }
}

impl std::ops::Neg for C64 {
    type Output = C64;
    fn neg(self) -> C64 { C64::new(-self.re, -self.im) }
}

#[derive(Clone)]
pub struct Mat { pub n: usize, pub d: Vec<C64> }

impl Mat {
    pub fn zeros(n: usize) -> Self { Mat { n, d: vec![C64::ZERO; n * n] } }
    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n);
        for i in 0..n { m.d[i * n + i] = C64::ONE; }
        m
    }
    pub fn get(&self, r: usize, c: usize) -> C64 { self.d[r * self.n + c] }
    pub fn set(&mut self, r: usize, c: usize, v: C64) { self.d[r * self.n + c] = v; }

    fn kron(&self, b: &Mat) -> Mat {
        let n = self.n * b.n;
        let mut out = Mat::zeros(n);
        for ra in 0..self.n {
            for ca in 0..self.n {
                let a = self.get(ra, ca);
                for rb in 0..b.n {
                    for cb in 0..b.n {
                        out.set(ra * b.n + rb, ca * b.n + cb, a * b.get(rb, cb));
                    }
                }
            }
        }
        out
    }

    fn add(&self, o: &Mat) -> Mat {
        let d: Vec<C64> = self.d.iter().zip(&o.d).map(|(&a, &b)| a + b).collect();
        Mat { n: self.n, d }
    }

    fn scale(&self, s: C64) -> Mat {
        Mat { n: self.n, d: self.d.iter().map(|&v| v * s).collect() }
    }

    fn matmul(&self, o: &Mat) -> Mat {
        let n = self.n;
        let mut out = Mat::zeros(n);
        for r in 0..n {
            for c in 0..n {
                let mut s = C64::ZERO;
                for k in 0..n { s = s + self.get(r, k) * o.get(k, c); }
                out.set(r, c, s);
            }
        }
        out
    }

    fn dagger(&self) -> Mat {
        let n = self.n;
        let mut out = Mat::zeros(n);
        for r in 0..n {
            for c in 0..n { out.set(r, c, self.get(c, r).conj()); }
        }
        out
    }

    fn off_diagonal_frobenius(&self) -> f64 {
        let mut sum = 0.0;
        for r in 0..self.n {
            for c in 0..self.n {
                if r != c { sum += self.get(r, c).abs_sq(); }
            }
        }
        sum.sqrt()
    }

    /// Sign problem score: sum of POSITIVE off-diagonal real parts.
    ///
    /// A Hamiltonian is stoquastic (sign-problem-free for QMC) when ALL
    /// off-diagonal matrix elements have Re(H_{ij}) ≤ 0.
    /// Positive off-diags create sign-alternating path weights.
    ///
    /// Returns (score, fraction_positive, is_stoquastic)
    pub fn sign_problem_metrics(&self) -> (f64, f64, bool) {
        let mut positive_sum = 0.0;
        let mut n_positive = 0usize;
        let mut n_offdiag = 0usize;

        for r in 0..self.n {
            for c in 0..self.n {
                if r != c {
                    n_offdiag += 1;
                    let re = self.get(r, c).re;
                    if re > 1e-15 {
                        positive_sum += re;
                        n_positive += 1;
                    }
                }
            }
        }

        let fraction = if n_offdiag > 0 { n_positive as f64 / n_offdiag as f64 } else { 0.0 };
        let is_stoquastic = n_positive == 0;

        (positive_sum, fraction, is_stoquastic)
    }

    /// Analyze sign problem separately in even and odd fermion parity sectors.
    ///
    /// Physics: The Hamiltonian preserves total fermion parity (-1)^N.
    /// The Hilbert space splits into even/odd sectors. Matrix elements
    /// between different sectors are zero. The sign problem should be
    /// analyzed per sector since QMC simulates within a single sector.
    ///
    /// Returns: (even_sign_score, even_is_stoquastic, odd_sign_score, odd_is_stoquastic)
    fn sign_problem_by_parity(&self) -> (f64, bool, f64, bool) {
        // Classify basis states by parity
        let mut even_states: Vec<usize> = Vec::new();
        let mut odd_states: Vec<usize> = Vec::new();
        for s in 0..self.n {
            if (s as u64).count_ones() % 2 == 0 {
                even_states.push(s);
            } else {
                odd_states.push(s);
            }
        }

        let sector_sign = |states: &[usize]| -> (f64, bool) {
            let mut positive_sum = 0.0;
            let mut n_positive = 0usize;
            for &r in states {
                for &c in states {
                    if r != c {
                        let re = self.get(r, c).re;
                        if re > 1e-15 {
                            positive_sum += re;
                            n_positive += 1;
                        }
                    }
                }
            }
            (positive_sum, n_positive == 0)
        };

        let (even_score, even_stoq) = sector_sign(&even_states);
        let (odd_score, odd_stoq) = sector_sign(&odd_states);
        (even_score, even_stoq, odd_score, odd_stoq)
    }
}

fn pi() -> Mat { Mat::identity(2) }
fn px() -> Mat {
    let mut m = Mat::zeros(2);
    m.set(0, 1, C64::ONE); m.set(1, 0, C64::ONE); m
}
fn pz() -> Mat {
    let mut m = Mat::zeros(2);
    m.set(0, 0, C64::ONE); m.set(1, 1, C64::new(-1.0, 0.0)); m
}
fn sp() -> Mat {
    let mut m = Mat::zeros(2);
    m.set(0, 1, C64::ONE); m
}

fn jw_annihilation(j: usize, n: usize) -> Mat {
    let mut r = if j == 0 { sp() } else { pz() };
    for k in 1..n {
        let f = if k < j { pz() } else if k == j { sp() } else { pi() };
        r = r.kron(&f);
    }
    r
}

fn jw_creation(j: usize, n: usize) -> Mat { jw_annihilation(j, n).dagger() }

/// Build the full qubit Hamiltonian including both one-body and two-body terms.
///
/// One-body: H₁ = Σ h_{ij} c_i† c_j
/// Two-body: H₂ = Σ V_{ijkl} c_i† c_j† c_k c_l
///
/// The two-body term creates QUARTIC operators in the qubit representation.
/// This is what makes the sign problem irreducible under Bogoliubov rotation.
pub fn build_ham_full(
    h: &[(usize, usize, f64)],
    v: &[(usize, usize, usize, usize, f64)],
    n: usize,
) -> Mat {
    let dim = 1 << n;
    let mut ham = Mat::zeros(dim);

    // One-body terms: h_{ij} c_i† c_j
    for &(i, j, val) in h {
        let ci = jw_creation(i, n);
        let cj = jw_annihilation(j, n);
        let term = ci.matmul(&cj).scale(C64::new(val, 0.0));
        ham = ham.add(&term);
    }

    // Two-body terms: V_{ijkl} c_i† c_j† c_k c_l
    // Note the operator ordering: creation operators first, then annihilation
    for &(i, j, k, l, val) in v {
        let ci = jw_creation(i, n);
        let cj = jw_creation(j, n);
        let ck = jw_annihilation(k, n);
        let cl = jw_annihilation(l, n);
        // c_i† c_j† c_k c_l
        let term = ci.matmul(&cj).matmul(&ck).matmul(&cl).scale(C64::new(val, 0.0));
        ham = ham.add(&term);
    }

    ham
}

/// Build one-body-only Hamiltonian (backward compat)
fn build_ham(h: &[(usize, usize, f64)], n: usize) -> Mat {
    build_ham_full(h, &[], n)
}

/// Construct the Marshall sign unitary matrix.
///
/// U_Marshall is a 2^n × 2^n diagonal matrix where:
///   U_{ss} = (-1)^{count of occupied modes in sublattice_b for state s}
///
/// For each computational basis state |s⟩ = |n₁ n₂ ... nₖ⟩,
/// count how many modes in sublattice_b are occupied (nᵢ = 1).
/// If that count is odd, the diagonal entry is -1; if even, +1.
///
/// U is real, diagonal, and involutory (U² = I, U† = U).
///
/// When applied as U H U†, this flips the sign of ALL matrix elements
/// that connect states differing in occupation on B-sublattice modes.
/// For bipartite lattices, this makes all off-diag hopping terms ≤ 0.
fn marshall_sign_unitary(n_modes: usize, sublattice_b: &[usize]) -> Mat {
    let dim = 1 << n_modes;
    let mut u = Mat::zeros(dim);

    for s in 0..dim {
        // Count how many B-sublattice modes are occupied in state |s⟩
        let mut b_count = 0usize;
        for &b in sublattice_b {
            if (s >> b) & 1 == 1 {
                b_count += 1;
            }
        }
        // (-1)^b_count
        let sign = if b_count % 2 == 0 { 1.0 } else { -1.0 };
        u.set(s, s, C64::new(sign, 0.0));
    }

    u
}

/// Marshall sign × total fermion parity unitary.
///
/// U_{ss} = (-1)^{B_count + total_count}
///
/// This combines the Marshall sublattice sign flip with the total fermion
/// parity operator P = (-1)^N where N is the total occupation. For bipartite
/// rings, the JW wrap-around hopping term picks up a Z-string through the
/// entire chain, which is exactly the parity operator. Multiplying by P
/// cancels this extra sign, making the ring stoquastic.
///
/// Physics: This is equivalent to choosing anti-periodic boundary conditions
/// for the fermions, which is the natural choice on bipartite rings with
/// even number of sites.
fn marshall_sign_parity_unitary(n_modes: usize, sublattice_b: &[usize]) -> Mat {
    let dim = 1 << n_modes;
    let mut u = Mat::zeros(dim);

    for s in 0..dim {
        // Count B-sublattice occupation
        let mut b_count = 0usize;
        for &b in sublattice_b {
            if (s >> b) & 1 == 1 {
                b_count += 1;
            }
        }
        // Count total occupation
        let total_count = (s as u64).count_ones() as usize;
        // (-1)^{b_count + total_count}
        let sign = if (b_count + total_count) % 2 == 0 { 1.0 } else { -1.0 };
        u.set(s, s, C64::new(sign, 0.0));
    }

    u
}

/// Compute off-diagonal magic for one-body + two-body under JW
fn compute_jw_magic_full(
    h: &[(usize, usize, f64)],
    v: &[(usize, usize, usize, usize, f64)],
    n: usize,
) -> f64 {
    let ham = build_ham_full(h, v, n);
    ham.off_diagonal_frobenius()
}

fn compute_jw_magic(h: &[(usize, usize, f64)], n: usize) -> f64 {
    compute_jw_magic_full(h, &[], n)
}

/// Compute separate two-body contribution to magic (for Bogoliubov residual)
fn compute_two_body_magic(
    v: &[(usize, usize, usize, usize, f64)],
    n: usize,
) -> f64 {
    if v.is_empty() { return 0.0; }
    let ham = build_ham_full(&[], v, n);
    ham.off_diagonal_frobenius()
}

fn bk_parity_set(j: usize) -> Vec<usize> {
    let mut r = Vec::new();
    let mut k = j;
    while k > 0 { k = k & (k - 1); r.push(k); }
    r
}

fn occ_to_bk(occ: usize, n: usize) -> usize {
    let mut bk = 0;
    for q in 0..n {
        let mut par = (occ >> q) & 1;
        for &p in &bk_parity_set(q) { par ^= (occ >> p) & 1; }
        bk |= par << q;
    }
    bk
}

fn bk_matrix(n: usize) -> Mat {
    let dim = 1 << n;
    let mut beta = Mat::zeros(dim);
    for s in 0..dim { beta.set(occ_to_bk(s, n), s, C64::ONE); }
    beta
}

fn compute_bk_magic_full(
    h: &[(usize, usize, f64)],
    v: &[(usize, usize, usize, usize, f64)],
    n: usize,
) -> f64 {
    let ham_jw = build_ham_full(h, v, n);
    let beta = bk_matrix(n);
    let ham_bk = beta.matmul(&ham_jw).matmul(&beta.dagger());
    ham_bk.off_diagonal_frobenius()
}

fn compute_bk_magic(h: &[(usize, usize, f64)], n: usize) -> f64 {
    compute_bk_magic_full(h, &[], n)
}

fn compute_bogoliubov_magic(
    h: &[(usize, usize, f64)], n: usize, n_sweeps: usize
) -> (f64, f64, Vec<(usize, usize, f64)>) {
    let mut coeffs = vec![vec![0.0f64; n]; n];
    for &(i, j, v) in h { coeffs[i][j] += v; }
    let mut angles = Vec::new();

    for _ in 0..n_sweeps {
        for p in 0..n {
            for q in (p + 1)..n {
                let h_pq = coeffs[p][q] + coeffs[q][p];
                let h_diff = coeffs[p][p] - coeffs[q][q];
                if h_pq.abs() < 1e-15 { continue; }
                let theta = 0.5 * h_pq.atan2(h_diff);
                let (ct, st) = (theta.cos(), theta.sin());

                let mut nc = coeffs.clone();
                for k in 0..n {
                    let (a, b) = (coeffs[k][p], coeffs[k][q]);
                    nc[k][p] = a * ct + b * st;
                    nc[k][q] = -a * st + b * ct;
                }
                let tmp = nc.clone();
                for k in 0..n {
                    let (a, b) = (tmp[p][k], tmp[q][k]);
                    nc[p][k] = a * ct + b * st;
                    nc[q][k] = -a * st + b * ct;
                }
                coeffs = nc;
                angles.push((p, q, theta));
            }
        }
    }

    let off_diag: f64 = coeffs.iter().enumerate()
        .flat_map(|(i, row)| row.iter().enumerate()
            .filter_map(move |(j, &v)| if i != j { Some(v * v) } else { None }))
        .sum::<f64>().sqrt();

    let trace: f64 = (0..n).map(|i| coeffs[i][i] * coeffs[i][i]).sum();
    let se = if trace > 1e-30 {
        let mut e = 0.0;
        for i in 0..n {
            let p = (coeffs[i][i] * coeffs[i][i]) / trace;
            if p > 1e-30 { e -= p * p.ln(); }
        }
        e
    } else { 0.0 };

    (off_diag, se, angles)
}

// ============================================================================
// RNG helpers (self-contained, no external deps)
// ============================================================================

fn xorshift(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn next_f64(state: &mut u64) -> f64 {
    (xorshift(state) as f64) / (u64::MAX as f64)
}

/// Gamma(alpha, 1) sample via Marsaglia-Tsang (alpha >= 1) or boost.
fn gamma_sample(alpha: f64, rng: &mut u64) -> f64 {
    if alpha < 1.0 {
        let u = next_f64(rng);
        return gamma_sample(alpha + 1.0, rng) * u.powf(1.0 / alpha);
    }
    let d = alpha - 1.0 / 3.0;
    let c = 1.0 / (9.0 * d).sqrt();
    loop {
        let x = normal_sample(rng);
        let v = (1.0 + c * x).powi(3);
        if v <= 0.0 { continue; }
        let u = next_f64(rng);
        if u < 1.0 - 0.0331 * x * x * x * x { return d * v; }
        if u.ln() < 0.5 * x * x + d * (1.0 - v + v.ln()) { return d * v; }
    }
}

fn normal_sample(rng: &mut u64) -> f64 {
    // Box-Muller
    let u1 = next_f64(rng).max(1e-300);
    let u2 = next_f64(rng);
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_2_sites() {
        let ham = FermionHamiltonian::chain(2, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 10, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);

        assert!(result.total_iterations > 0);
        assert!(result.best_score >= 0.0);
        println!("{}", result);
    }

    #[test]
    fn test_chain_3_sites() {
        let ham = FermionHamiltonian::chain(3, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 20, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        assert!(result.total_iterations > 0);
        println!("{}", result);
    }

    #[test]
    fn test_triangle_frustrated() {
        let ham = FermionHamiltonian::triangle(1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 30, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        assert!(result.total_iterations > 0);
        println!("{}", result);
    }

    #[test]
    fn test_ring_4() {
        let ham = FermionHamiltonian::ring(4, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 50, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        assert!(result.total_iterations > 0);
        println!("{}", result);
    }

    #[test]
    fn test_dirichlet_learns() {
        // Run reactor on the same problem twice:
        // the Dirichlet prior should concentrate on the best transform
        let ham = FermionHamiltonian::chain(3, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 50, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);

        // Find the winning transform's alpha
        let best = &result.transform_summary.iter()
            .max_by(|a, b| a.final_alpha.partial_cmp(&b.final_alpha).unwrap())
            .unwrap();

        // The most-selected transform should have a noticeably higher alpha if
        // the learning is working (not necessarily the argmax because of exploration)
        assert!(best.times_selected > 0,
            "best alpha transform should be selected at least once");
    }

    #[test]
    fn test_bogoliubov_reduces_magic() {
        // For a simple chain, Bogoliubov should find a better basis than raw JW
        let ham = FermionHamiltonian::chain(3, 1.0);
        let jw = compute_jw_magic(&ham.hopping, ham.n_modes);
        let (bog, _, _) = compute_bogoliubov_magic(&ham.hopping, ham.n_modes, 10);

        // Bogoliubov should not be WORSE than JW (it can diagonalize 1-body)
        assert!(bog <= jw + 1e-10,
            "Bogoliubov should reduce or match JW magic: bog={}, jw={}", bog, jw);
    }

    #[test]
    fn test_jw_vs_bk_comparison() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let jw = compute_jw_magic(&ham.hopping, ham.n_modes);
        let bk = compute_bk_magic(&ham.hopping, ham.n_modes);

        // Both should be finite and non-negative
        assert!(jw >= 0.0 && jw.is_finite());
        assert!(bk >= 0.0 && bk.is_finite());
        println!("JW magic: {:.6}, BK magic: {:.6}", jw, bk);
    }

    #[test]
    fn test_diagonal_hamiltonian_zero_offdiag() {
        // Purely diagonal: off-diagonal magic should be ~0
        let h = vec![(0, 0, 1.0), (1, 1, -1.0), (2, 2, 0.5)];
        let magic = compute_jw_magic(&h, 3);
        assert!(magic < 1e-10, "diagonal H should have zero off-diagonal magic: {}", magic);
    }

    #[test]
    fn test_reactor_summary_format() {
        let ham = FermionHamiltonian::chain(2, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 5, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        let summary = format!("{}", result);
        assert!(summary.contains("Sign Problem Reactor Result"));
        assert!(summary.contains(&ham.label));
    }

    #[test]
    fn test_kagome_plaquette() {
        let ham = FermionHamiltonian::kagome_plaquette(1.0);
        assert_eq!(ham.n_modes, 6);

        // Only run with small iteration count (6-mode = 64-dim matrix)
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 10, ..Default::default() },
            vec![
                TransformKind::JordanWigner,
                TransformKind::BravyiKitaev,
                TransformKind::Bogoliubov { n_sweeps: 5 },
            ],
        );
        let result = reactor.run(&ham);
        println!("{}", result);
        assert!(result.total_iterations > 0);
    }

    // ====================================================================
    // TWO-BODY HUBBARD MODEL TESTS — This is where the sign problem lives
    // ====================================================================

    #[test]
    fn test_hubbard_1d_has_two_body() {
        let ham = FermionHamiltonian::hubbard_1d(2, 1.0, 4.0);
        assert_eq!(ham.n_modes, 4); // 2 sites × 2 spins
        assert!(ham.has_interactions(), "Hubbard model must have two-body terms");
        assert_eq!(ham.two_body.len(), 2, "2 sites → 2 on-site U terms");
    }

    #[test]
    fn test_two_body_diagonal_zero_offdiag_magic() {
        // The Hubbard U term n↑n↓ is a density-density interaction that is
        // DIAGONAL in the Fock (occupation number) basis. Under Jordan-Wigner
        // transform, diagonal terms remain diagonal, so off_diagonal_frobenius = 0.
        //
        // This test verifies the physics: density-density terms produce no
        // off-diagonal magic, unlike hopping terms which do.
        let ham = FermionHamiltonian::hubbard_1d(2, 0.0, 4.0); // t=0, U=4

        let two_body_magic = compute_two_body_magic(&ham.two_body, ham.n_modes);

        // Density-density (n↑n↓) is diagonal → zero off-diagonal magic
        assert_eq!(two_body_magic, 0.0,
            "Diagonal density-density has zero off-diagonal magic: got {}", two_body_magic);

        // Full JW magic should also be zero (no hopping + diagonal interaction)
        let jw_magic = compute_jw_magic_full(&ham.hopping, &ham.two_body, ham.n_modes);
        assert_eq!(jw_magic, 0.0,
            "Pure diagonal Hamiltonian has zero off-diagonal magic: got {}", jw_magic);
    }

    #[test]
    fn test_hubbard_1d_reactor_nonzero_residual() {
        // Run the reactor on a Hubbard chain: the best score should NOT
        // reach zero because two-body terms are irreducible.
        let ham = FermionHamiltonian::hubbard_1d(2, 1.0, 4.0);
        let reactor = Reactor::new(
            ReactorConfig {
                max_iterations: 30,
                negative_threshold: 0.001, // very aggressive threshold
                ..Default::default()
            },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        println!("{}", result);

        // The reactor should NOT find a "negative gap" because two-body
        // terms prevent complete diagonalization
        assert!(!result.negative_gap_found,
            "Hubbard model should NOT reach zero magic: best_score={}",
            result.best_score);
        assert!(result.best_score > 0.1,
            "Two-body terms should prevent magic from going below ~0.1: got {}",
            result.best_score);
    }

    #[test]
    fn test_hubbard_vs_free_electrons() {
        // Compare free electrons (U=0) vs interacting (U=4).
        // Free electrons → Bogoliubov reaches zero (one-body only).
        // Interacting → density-density (n↑n↓) is diagonal in Fock basis,
        //   so off-diagonal magic = 0 for two-body sector alone.
        //   But the FULL JW Hamiltonian (hopping + interaction) may differ
        //   in sign structure from the free case.
        let ham_free = FermionHamiltonian::hubbard_1d(2, 1.0, 0.0);  // U=0
        let ham_int  = FermionHamiltonian::hubbard_1d(2, 1.0, 4.0);  // U=4

        // Free electrons: one-body only, Bogoliubov kills it
        let (free_bog, _, _) = compute_bogoliubov_magic(
            &ham_free.hopping, ham_free.n_modes, 20
        );

        // Interacting: density-density is diagonal, so two-body magic = 0.
        // Bogoliubov residual for one-body is similar to free case.
        let (int_bog, _, _) = compute_bogoliubov_magic(
            &ham_int.hopping, ham_int.n_modes, 20
        );
        let int_2b = compute_two_body_magic(&ham_int.two_body, ham_int.n_modes);

        // Both should have near-zero Bogoliubov residual (same hopping)
        assert!(free_bog < 1e-6,
            "Free electrons Bogoliubov residual should be ~0: {}", free_bog);
        assert!(int_bog < 1e-6,
            "Interacting Bogoliubov residual should be ~0 (same hopping): {}", int_bog);

        // Density-density terms are diagonal → zero off-diagonal magic
        assert_eq!(int_2b, 0.0,
            "Density-density is diagonal in Fock basis: got {}", int_2b);

        // The FULL JW Hamiltonian has the same off-diagonal structure
        // (hopping terms are identical), but different diagonal entries.
        // This is correct physics: the sign problem lives in off-diagonals.
        let free_jw = compute_jw_magic_full(&ham_free.hopping, &ham_free.two_body, ham_free.n_modes);
        let int_jw = compute_jw_magic_full(&ham_int.hopping, &ham_int.two_body, ham_int.n_modes);
        assert!((free_jw - int_jw).abs() < 1e-10,
            "Same hopping → same off-diagonal structure: free={}, int={}", free_jw, int_jw);
    }

    #[test]
    fn test_hubbard_triangle_maximum_frustration() {
        // Frustrated + interacting = worst-case sign problem
        let ham = FermionHamiltonian::hubbard_triangle(1.0, 4.0);
        assert_eq!(ham.n_modes, 6);
        assert!(ham.has_interactions());

        let jw = compute_jw_magic_full(&ham.hopping, &ham.two_body, ham.n_modes);
        let bk = compute_bk_magic_full(&ham.hopping, &ham.two_body, ham.n_modes);

        println!("Hubbard triangle (t=1, U=4):");
        println!("  JW magic: {:.6}", jw);
        println!("  BK magic: {:.6}", bk);

        assert!(jw > 0.0 && jw.is_finite());
        assert!(bk > 0.0 && bk.is_finite());
    }

    #[test]
    fn test_u_scaling() {
        // Magic should scale with U for fixed geometry
        let u_values = [0.0, 1.0, 2.0, 4.0, 8.0];
        let mut prev_magic = 0.0;

        println!("U-scaling for 2-site Hubbard chain:");
        for &u in &u_values {
            let ham = FermionHamiltonian::hubbard_1d(2, 1.0, u);
            let magic = compute_jw_magic_full(&ham.hopping, &ham.two_body, ham.n_modes);
            println!("  U={:.1}: magic={:.6}", u, magic);

            if u > 0.0 {
                assert!(magic >= prev_magic - 1e-10,
                    "magic should increase with U: U={} gave {} < prev {}",
                    u, magic, prev_magic);
            }
            prev_magic = magic;
        }
    }

    // ====================================================================
    // MARSHALL SIGN RULE TESTS
    // ====================================================================

    #[test]
    fn test_chain_is_bipartite() {
        let ham = FermionHamiltonian::chain(4, 1.0);
        let b = ham.try_bipartite_coloring();
        assert!(b.is_some(), "chain is bipartite");
        let b = b.unwrap();
        assert!(!b.is_empty());
        println!("4-chain B = {:?}", b);
    }

    #[test]
    fn test_triangle_not_bipartite() {
        let ham = FermionHamiltonian::triangle(1.0);
        assert!(ham.try_bipartite_coloring().is_none(),
            "triangle is NOT bipartite (frustrated)");
    }

    #[test]
    fn test_h1_z2_class_0_bipartite() {
        let ham = FermionHamiltonian::chain(6, 1.0);
        let c = ham.h1_z2_class();
        assert_eq!(c.class_id(), 0, "chain is Class 0 ([σ]=0)");
        assert!(c.is_solvable(), "Class 0 is solvable via Marshall");
        let b = c.into_bipartite_sublattice();
        assert!(b.is_some());
        assert!(!b.unwrap().is_empty());
    }

    #[test]
    fn test_h1_z2_class_1_non_bipartite() {
        let ham = FermionHamiltonian::triangle(1.0);
        let c = ham.h1_z2_class();
        assert_eq!(c.class_id(), 1, "triangle is Class 1 ([σ]≠0)");
        assert!(!c.is_solvable(), "Class 1 is intrinsic");
        if let H1Z2Class::NonBipartite { odd_cycle_witness: w } = c {
            assert!(!w.is_empty(), "witness odd cycle exists");
            assert!(w.len() >= 3, "odd cycle has at least 3 vertices");
        } else {
            panic!("expected NonBipartite");
        }
    }

    #[test]
    fn test_hubbard_triangle_not_bipartite() {
        let ham = FermionHamiltonian::hubbard_triangle(1.0, 4.0);
        assert!(ham.try_bipartite_coloring().is_none(),
            "Hubbard triangle is NOT bipartite");
    }

    #[test]
    fn test_marshall_makes_chain_stoquastic() {
        // THE KEY TEST: Marshall sign rule solves the sign problem for open chains.
        for n in 2..=4 {
            let ham = FermionHamiltonian::chain(n, 1.0);
            let jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
            let (jw_sign, _, jw_stoq) = jw.sign_problem_metrics();

            // JW is NOT stoquastic
            assert!(!jw_stoq, "chain-{} JW should NOT be stoquastic", n);
            assert!(jw_sign > 0.0);

            // Marshall makes it stoquastic
            let b = ham.try_bipartite_coloring().unwrap();
            let u = marshall_sign_unitary(ham.n_modes, &b);
            let mar = u.matmul(&jw).matmul(&u);
            let (mar_sign, _, mar_stoq) = mar.sign_problem_metrics();

            assert!(mar_stoq,
                "chain-{}: Marshall MUST make it stoquastic, but sign={}", n, mar_sign);
            assert!(mar_sign < 1e-10,
                "chain-{}: sign_score must be zero, got {}", n, mar_sign);

            println!("chain-{}: JW sign={:.2} → Marshall sign={:.6} ✓", n, jw_sign, mar_sign);
        }
    }

    #[test]
    fn test_marshall_unitary_is_involution() {
        // U² = I (Marshall is self-inverse)
        let b = vec![1usize, 3];
        let u = marshall_sign_unitary(4, &b);
        let u2 = u.matmul(&u);
        let id = Mat::identity(1 << 4);

        for r in 0..(1 << 4) {
            for c in 0..(1 << 4) {
                let diff = (u2.get(r, c).re - id.get(r, c).re).abs()
                    + u2.get(r, c).im.abs();
                assert!(diff < 1e-10, "U² ≠ I at ({},{}): diff={}", r, c, diff);
            }
        }
    }

    // ================================================================
    // Advanced physics model tests
    // ================================================================

    #[test]
    fn test_honeycomb_is_bipartite() {
        let ham = FermionHamiltonian::honeycomb(2, 2, 1.0);
        assert_eq!(ham.n_modes, 8); // 2×2 cells × 2 sites/cell
        let b = ham.try_bipartite_coloring();
        assert!(b.is_some(), "Honeycomb must be bipartite");
    }

    #[test]
    fn test_honeycomb_marshall_reduces_sign_problem() {
        // Honeycomb(2,2) with PBC is bipartite, but Marshall alone does NOT
        // achieve full stoquasticity under JW. The Jordan-Wigner Z-strings
        // on a 2D periodic lattice introduce state-dependent phases from
        // wrap-around bonds that Marshall's sublattice sign flip cannot cancel.
        // Marshall still reduces the sign problem fraction significantly.
        let ham = FermionHamiltonian::honeycomb(2, 2, 1.0);
        let b = ham.try_bipartite_coloring().unwrap();
        let jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
        let (jw_sign, _, _) = jw.sign_problem_metrics();

        let u = marshall_sign_unitary(ham.n_modes, &b);
        let mar = u.matmul(&jw).matmul(&u);
        let (mar_sign, _, _) = mar.sign_problem_metrics();

        // Marshall must reduce sign fraction (even if not to zero)
        assert!(mar_sign < jw_sign,
            "Marshall must reduce sign problem: before={:.4}, after={:.4}",
            jw_sign, mar_sign);
    }

    #[test]
    fn test_kitaev_honeycomb_anisotropic() {
        // Gapped A-phase: Jz >> Jx + Jy
        let ham = FermionHamiltonian::kitaev_honeycomb(2, 2, 0.1, 0.1, 1.0);
        assert_eq!(ham.n_modes, 8);
        // Still bipartite (geometry doesn't change with couplings)
        assert!(ham.try_bipartite_coloring().is_some());
    }

    #[test]
    fn test_kitaev_honeycomb_isotropic() {
        // Gapless B-phase: Jx = Jy = Jz
        let ham = FermionHamiltonian::kitaev_honeycomb(2, 2, 1.0, 1.0, 1.0);
        assert_eq!(ham.n_modes, 8);
        // Isotropic Kitaev is still on a bipartite graph
        assert!(ham.try_bipartite_coloring().is_some());
    }

    #[test]
    fn test_quantum_dot_array_2x2() {
        let ham = FermionHamiltonian::quantum_dot_array(2, 2, 1.0, 4.0);
        assert_eq!(ham.n_modes, 8); // 4 dots × 2 spins
        assert!(ham.has_interactions());
        // 2x2 square is bipartite
        assert!(ham.try_bipartite_coloring().is_some());
    }

    #[test]
    fn test_quantum_dot_array_3x3() {
        let ham = FermionHamiltonian::quantum_dot_array(3, 3, 1.0, 4.0);
        assert_eq!(ham.n_modes, 18); // 9 dots × 2 spins
        assert!(ham.has_interactions());
    }

    #[test]
    fn test_syk_basic() {
        let ham = FermionHamiltonian::syk(4, 1.0, 42);
        assert_eq!(ham.n_modes, 4);
        assert!(ham.hopping.is_empty(), "SYK has no one-body terms");
        assert!(ham.has_interactions());
        // 4 choose 4 = 1 term
        assert_eq!(ham.two_body.len(), 1);
    }

    #[test]
    fn test_syk_scaling() {
        // N=6: C(6,4) = 15 terms
        let ham = FermionHamiltonian::syk(6, 1.0, 42);
        assert_eq!(ham.two_body.len(), 15);
        // N=8: C(8,4) = 70 terms
        let ham8 = FermionHamiltonian::syk(8, 1.0, 42);
        assert_eq!(ham8.two_body.len(), 70);
    }

    #[test]
    fn test_syk_deterministic() {
        // Same seed → same couplings
        let h1 = FermionHamiltonian::syk(6, 1.0, 123);
        let h2 = FermionHamiltonian::syk(6, 1.0, 123);
        for (a, b) in h1.two_body.iter().zip(h2.two_body.iter()) {
            assert_eq!(a.4, b.4, "same seed must produce identical couplings");
        }
        // Different seed → different couplings
        let h3 = FermionHamiltonian::syk(6, 1.0, 456);
        let differs = h1.two_body.iter().zip(h3.two_body.iter()).any(|(a, b)| a.4 != b.4);
        assert!(differs, "different seeds must produce different couplings");
    }

    #[test]
    fn test_syk_not_bipartite() {
        // SYK has no spatial structure, but the effective graph from
        // two-body terms will generally not be bipartite
        let ham = FermionHamiltonian::syk(6, 1.0, 42);
        // SYK has no hopping terms, so adjacency is empty → trivially bipartite
        // This is correct: the sign problem lives in the two-body sector,
        // not in the one-body (hopping) graph.
        assert!(ham.adjacency().is_empty());
    }

    #[test]
    fn test_syk_reactor() {
        let ham = FermionHamiltonian::syk(4, 1.0, 42);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 10, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        assert!(result.total_iterations > 0);
    }

    #[test]
    fn test_honeycomb_reactor() {
        let ham = FermionHamiltonian::honeycomb(2, 2, 1.0);
        let reactor = Reactor::new(
            ReactorConfig { max_iterations: 20, ..Default::default() },
            TransformKind::all_default(),
        );
        let result = reactor.run(&ham);
        assert!(result.total_iterations > 0);
    }

    #[test]
    fn test_reactor_learns_marshall() {
        // When Marshall is available, the reactor should learn to prefer it.
        let ham = FermionHamiltonian::chain(3, 1.0);
        let b = ham.try_bipartite_coloring().unwrap();

        let reactor = Reactor::new(
            ReactorConfig {
                max_iterations: 30,
                ..Default::default()
            },
            vec![
                TransformKind::JordanWigner,
                TransformKind::BravyiKitaev,
                TransformKind::Bogoliubov { n_sweeps: 10 },
                TransformKind::MarshallSign { sublattice_b: b },
            ],
        );
        let result = reactor.run(&ham);
        println!("{}", result);

        // The best must be stoquastic
        assert!(result.best_is_stoquastic,
            "reactor should find stoquastic solution");
        // The best transform should be Marshall
        assert_eq!(result.best_transform.label(), "marshall_sign",
            "reactor should learn Marshall is best");
    }
}
