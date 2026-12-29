//! Statement mutations of DualWitness.CombinatorialCertificates that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports DualWitness.LinearCertificates; LEAN_PATH points at the library build.
//! If OMEGA_WAVE_OLEAN names a directory of extra .olean files (a build of
//! LinearCertificates made outside the library), it is overlaid on the library build:
//! Lean resolves a package root such as ProjectionObstruction to the first LEAN_PATH entry
//! that contains it, so the two trees are merged by symlinks into one temporary root.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "lean4/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean";
const STEM: &str = "CombinatorialCertificates";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_cut_capacity_counts_backward_arcs",
        "if SourceSide N S (tail k) ∧ ¬ SourceSide N S (head k) then cap k else 0)",
        "if ¬ SourceSide N S (tail k) ∧ SourceSide N S (head k) then cap k else 0)",
    ),
    ("M2_flow_drops_nonnegativity", "(∀ k, k < E → 0 ≤ f k ∧ f k ≤ cap k)", "(∀ k, k < E → f k ≤ cap k)"),
    ("M3_cut_drops_sink_out", "s < N ∧ S s = true ∧ S t = false", "s < N ∧ S s = true"),
    ("M4_perfect_assignment_drops_injectivity", "∀ i, i < n → ∀ i', i' < n → σ i = σ i' → i = i'", "True"),
    (
        "M5_potentials_inequality_flipped",
        "allowed i j = true → u i + v j ≤ c i j",
        "allowed i j = true → c i j ≤ u i + v j",
    ),
    (
        "M6_assignment_fixture_bound_six",
        "∀ τ, PerfectAssignment 3 as3A τ → 5 ≤ assignCost 3 as3C τ",
        "∀ τ, PerfectAssignment 3 as3A τ → 6 ≤ assignCost 3 as3C τ",
    ),
    ("M7_diamond_max_flow_four", "netOut 5 dmTail dmHead g 0 ≤ 5", "netOut 5 dmTail dmHead g 0 ≤ 4"),
    (
        "M8_hall_violator_non_strict",
        "(hlt : (nbr n allowed S).length < S.length)",
        "(hlt : (nbr n allowed S).length ≤ S.length)",
    ),
    ("M9_perm_reindex_range_widened", "(∀ i, i < n → τ i < n) →", "(∀ i, i < n → τ i < n + 1) →"),
    ("M10_hall_fixture_neighbourhood_wrong", "nbr 3 hall4A [0, 1] = [0]", "nbr 3 hall4A [0, 1] = [0, 2]"),
    (
        "M11_assignment_potential_entry_wrong",
        "def as3V : Nat → Int := vec [0, -2, 0]",
        "def as3V : Nat → Int := vec [0, -1, 0]",
    ),
    (
        "M12_backward_arc_flow_one",
        "(¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by",
        "(¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 1) := by",
    ),
    (
        "M13_potentials_bound_drops_dual",
        "(u v : Nat → Int) (hp : PotentialsFeasible n allowed c u v) (τ : Nat → Nat)",
        "(u v : Nat → Int) (τ : Nat → Nat)",
    ),
    (
        "M14_diamond_cut_capacity_four",
        "IsCut 4 0 3 dmCut ∧ cutCap 4 5 dmTail dmHead dmCap dmCut = 5",
        "IsCut 4 0 3 dmCut ∧ cutCap 4 5 dmTail dmHead dmCap dmCut = 4",
    ),
    (
        "M15_slackness_converse_drops_conservation",
        concat!(
            "    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0)\n",
            "    (hsl",
        ),
        "    (hsl",
    ),
    (
        "M16_forward_cut_arc_empty",
        concat!(
            "(SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = cap k) ∧\n",
            "      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by\n",
            "  intro k hk\n",
            "  rw",
        ),
        concat!(
            "(SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = 0) ∧\n",
            "      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by\n",
            "  intro k hk\n",
            "  rw",
        ),
    ),
    (
        "M17_pigeonhole_drops_nodup",
        "∀ (S T : List Nat), S.Nodup → (∀ x, x ∈ S → g x ∈ T)",
        "∀ (S T : List Nat), (∀ x, x ∈ S → g x ∈ T)",
    ),
    (
        "M18_zero_gap_strict",
        "PerfectAssignment n allowed τ → assignCost n c σ ≤ assignCost n c τ := by",
        "PerfectAssignment n allowed τ → assignCost n c σ < assignCost n c τ := by",
    ),
    (
        "M19_hall_cover_drops_cover",
        "    (hcover : ∀ i, i ∈ S → ∀ j, j < n → allowed i j = true → j ∈ T)\n",
        "",
    ),
    (
        "M20_cross_flow_drops_conservation",
        concat!(
            "    (S : Nat → Bool) (hcut : IsCut N s t S)\n",
            "    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0) :\n",
            "    netOut E tail head f s = crossFlow",
        ),
        concat!(
            "    (S : Nat → Bool) (hcut : IsCut N s t S) :\n",
            "    netOut E tail head f s = crossFlow",
        ),
    ),
    (
        "M21_min_cut_reversed",
        "IsCut N s t S' → cutCap N E tail head cap S ≤ cutCap N E tail head cap S')",
        "IsCut N s t S' → cutCap N E tail head cap S' ≤ cutCap N E tail head cap S)",
    ),
    (
        "M22_source_side_drops_node_range",
        "def SourceSide (N : Nat) (S : Nat → Bool) (v : Nat) : Prop := v < N ∧ S v = true",
        "def SourceSide (N : Nat) (S : Nat → Bool) (v : Nat) : Prop := S v = true",
    ),
    ("M23_hall_cover_non_strict", "(hlt : T.length < S.length)", "(hlt : T.length ≤ S.length)"),
    (
        "M24_termwise_drops_le",
        concat!(
            "(h : ∀ k, k < n → a k ≤ b k)\n",
            "    (he",
        ),
        "(he",
    ),
    (
        "M25_cut_optimal_drops_equal_value",
        concat!(
            "    (heq : cutCap N E tail head cap S = netOut E tail head f s) :\n",
            "    (∀ g,",
        ),
        concat!(
            "    :\n",
            "    (∀ g,",
        ),
    ),
    (
        "M26_minimiser_value_off_by_one",
        "(∃ τ, PerfectAssignment n allowed τ ∧ assignCost n c τ = sum n u + sum n v)",
        "(∃ τ, PerfectAssignment n allowed τ ∧ assignCost n c τ = sum n u + sum n v + 1)",
    ),
];

/// LEAN_PATH is the library build, or its overlay with OMEGA_WAVE_OLEAN (the extra files win on a clash).
/// The second value keeps the overlay directory alive for the test.
fn cfg() -> (lm::Config, Option<lm::TempDir>) {
    let (path, guard) = lm::lean_path_with_wave_overlay(true);
    (lm::Config { source: SOURCE, stem: STEM, runner: lm::Runner::Lean { lean_path: Some(path) }, timeout_secs: None }, guard)
}

/// Needs no compiler: every mutation site is present exactly once in the unmutated source.
#[test]
fn mutation_sites_occur_exactly_once() {
    let sites: Vec<(&str, &str)> = MUTATIONS.iter().map(|m| (m.0, m.1)).collect();
    lm::assert_sites_unique(SOURCE, &sites);
}

#[test]
fn test_original_compiles() {
    if lm::enabled() {
        let (cfg, _guard) = cfg();
        lm::assert_original_compiles(&cfg);
    }
}

#[test]
fn test_mutations_fail_to_compile() {
    if lm::enabled() {
        let (cfg, _guard) = cfg();
        lm::assert_mutations_fail(&cfg, MUTATIONS, 1);
    }
}
