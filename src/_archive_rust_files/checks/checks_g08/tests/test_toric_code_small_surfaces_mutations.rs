//! Statement mutations of ToricCodeSmallSurfaces that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports ToricSyndromeCorrespondence, WdpBatch2, TseitinParity and
//! TorsionPairingCertificate; LEAN_PATH points at the library build. If OMEGA_WAVE_OLEAN
//! names a directory of extra built modules, its files are merged with the library build
//! into one temporary search root (Lean resolves a package directory from a single root);
//! library files are linked first, so a stale extra olean never shadows the library.
//! Mutants compile in parallel on WORKERS threads.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/ToricCodeSmallSurfaces.lean";
const STEM: &str = "ToricCodeSmallSurfaces";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    ("M1_rp2_star_rank_six", "rankStar rp2SixVertex = 5 ∧", "rankStar rp2SixVertex = 6 ∧"),
    ("M2_rp2_plaquette_rank_ten", "rankPlaq rp2SixVertex = 9 ∧", "rankPlaq rp2SixVertex = 10 ∧"),
    ("M3_klein_count_one", "logicalCount klein3x3 = 2 := by", "logicalCount klein3x3 = 1 := by"),
    (
        "M4_torus_one_vertex_count_four",
        "logicalCount torusOneVertex = 2 := by",
        "logicalCount torusOneVertex = 4 := by",
    ),
    (
        "M5_sector_empty_drops_wellformed",
        "(hw : WF n es) (ho : chargeSum n ch % 2 = 1) : sectorCount n es ch = 0 := by",
        "(ho : chargeSum n ch % 2 = 1) : sectorCount n es ch = 0 := by",
    ),
    ("M6_sector_exponent_drops_one", "2 ^ (es.length + 1 - n)", "2 ^ (es.length - n)"),
    (
        "M7_plaquette_multiplicity_not_mod_two",
        "(List.range s.edges.length).map (fun e => w.count e % 2 == 1)",
        "(List.range s.edges.length).map (fun e => w.count e != 0)",
    ),
    (
        "M8_star_multiplicity_not_mod_two",
        "(incAux v 0 s.edges).count e % 2 == 1)",
        "(incAux v 0 s.edges).count e != 0)",
    ),
    ("M9_klein_face_edge_changed", "[14, 16, 0, 17]]", "[14, 16, 0, 1]]"),
    ("M10_rp2_z_logical_not_a_cycle", "[support 15 [12, 13, 14]]", "[support 15 [12, 13, 4]]"),
    (
        "M11_klein_x_logicals_swapped",
        "[support 18 [4, 6, 13], support 18 [15, 16, 17]]",
        "[support 18 [15, 16, 17], support 18 [4, 6, 13]]",
    ),
    ("M12_disconnected_made_connected", "connected 4 twoEdges = false", "connected 4 twoEdges = true"),
    (
        "M13_flux_even_pattern",
        "(ho : (flux.map (fun p => if p.2 then 1 else 0)).sum % 2 = 1) :",
        "(ho : (flux.map (fun p => if p.2 then 1 else 0)).sum % 2 = 0) :",
    ),
    ("M14_k4_star_rank_four", "rankStar (graphComplex 4 k4) = 3", "rankStar (graphComplex 4 k4) = 4"),
    (
        "M15_rp2_euler_off_by_one",
        "logicalCount rp2SixVertex + 6 + 10 = 15 + 2",
        "logicalCount rp2SixVertex + 6 + 10 = 15 + 1",
    ),
    (
        "M16_rp2_rows_wrong_transpose",
        "transposeBool 6 (modTwo rp2Delta0Table)",
        "transposeBool 5 (modTwo rp2Delta0Table)",
    ),
    ("M17_flux_drops_even_use", "    (he : AllEven (flux.map Prod.fst))\n", ""),
    (
        "M18_star_column_drops_wellformed",
        "(es : List (Nat × Nat)) (hw : WF n es) (e : Nat) :",
        "(es : List (Nat × Nat)) (e : Nat) :",
    ),
    (
        "M19_plaq_column_drops_even_use",
        concat!(
            "(e : Nat)\n",
            "    (heven : faces.flatten.count e % 2 = 0) :",
        ),
        "(e : Nat) :",
    ),
    ("M20_rp2_flux_index_out_of_range", "∀ t0, t0 < 10 →\n", "∀ t0, t0 < 11 →\n"),
    (
        "M21_tetrahedron_count_one",
        "logicalCount tetrahedron = 0 := by",
        "logicalCount tetrahedron = 1 := by",
    ),
    (
        "M22_disconnected_count_one",
        "sectorCount 4 twoEdges (chargeOf [1, 0, 1, 0]) = 0 := by",
        "sectorCount 4 twoEdges (chargeOf [1, 0, 1, 0]) = 1 := by",
    ),
    ("M23_klein_count_called_odd", "2 * g ≠ logicalCount rp2SixVertex ∧", "2 * g ≠ logicalCount klein3x3 ∧"),
];

/// LEAN_PATH is the library build, or its overlay with OMEGA_WAVE_OLEAN (library files win on a clash).
/// The second value keeps the overlay directory alive for the test.
fn cfg() -> (lm::Config, Option<lm::TempDir>) {
    let (path, guard) = lm::lean_path_with_wave_overlay(false);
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
        lm::assert_mutations_fail(&cfg, MUTATIONS, 4);
    }
}
