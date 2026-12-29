//! Statement mutations of GenesisIsoTransport that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition or one fixture so that a stated
//! fact becomes false. Gated like the other real-Lean mutation tests; the mutants compile with
//! plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/WitnessedDifference/GenesisIsoTransport.lean";
const STEM: &str = "GenesisIsoTransport";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_oneOrbit_iso_wrong_image",
        "    (hj : j < r.data) : OneOrbit r i j ↔ OneOrbit s (σ.dmap i) (σ.dmap j) :=\n",
        "    (hj : j < r.data) : OneOrbit r i j ↔ OneOrbit s (σ.dmap i) (σ.dmap i) :=\n",
    ),
    (
        "M2_reqMember_iso_wrong_image",
        "    (hj : j < r.data) : ReqMember r i j ↔ ReqMember s (σ.dmap i) (σ.dmap j) := by\n",
        "    (hj : j < r.data) : ReqMember r i j ↔ ReqMember s (σ.dmap i) (σ.dmap i) := by\n",
    ),
    (
        "M3_e1_flip_demands_only_collapsed",
        "    ReadDemand E1.flip r i j ↔ (collapsed r i j ∨ separable r i j) := by\n",
        "    ReadDemand E1.flip r i j ↔ collapsed r i j := by\n",
    ),
    (
        "M4_e1_flip_never_demands",
        "theorem e1_never_demands (r : RungRegime) (i j : Nat) : ¬ ReadDemand E1 r i j := by\n",
        "theorem e1_never_demands (r : RungRegime) (i j : Nat) : ¬ ReadDemand E1.flip r i j := by\n",
    ),
    (
        "M5_e8_quiet_without_reqs_dropped",
        "theorem e8_quiet_without_reqs (r : RungRegime) (hr : r.reqs = []) (i j : Nat) :\n",
        "theorem e8_quiet_without_reqs (r : RungRegime) (i j : Nat) :\n",
    ),
    (
        "M6_oneOrbit_symm_without_admitted",
        concat!(
            "theorem oneOrbit_symm {r : RungRegime} {i j : Nat} (hi : i < r.data)\n",
            "    (h : OneOrbit r i j)",
        ),
        concat!(
            "theorem oneOrbit_symm {r : RungRegime} {i j : Nat}\n",
            "    (h : OneOrbit r i j)",
        ),
    ),
    (
        "M7_oneOrbit_refl_without_sorted",
        "theorem oneOrbit_refl {r : RungRegime} (hreqs : ∀ q ∈ r.reqs, q.1 ≤ q.2) (i : Nat) :\n",
        "theorem oneOrbit_refl {r : RungRegime} (i : Nat) :\n",
    ),
    (
        "M8_carried_e3_iff_non_invariant",
        "theorem carried_e3_iff_e4 : Carried E3 ↔ Carried E4 :=\n",
        "theorem carried_e3_iff_e4 : Carried E3 ↔ Carried (Reading.mk (fun _ a _ => a = 0) (fun _ _ _ => False)) :=\n",
    ),
    (
        "M9_genL_three_data",
        "def genL : RungRegime := ⟨2, [], [], [], []⟩\n",
        "def genL : RungRegime := ⟨3, [], [], [], []⟩\n",
    ),
    (
        "M10_e3_quiet_becomes_demand",
        "theorem e3_quiet_at_genL : ¬ ReadDemand E3 genL 0 1 :=\n",
        "theorem e3_quiet_at_genL : ReadDemand E3 genL 0 1 :=\n",
    ),
    (
        "M11_orbit_fixture_admitted_range",
        "    ¬ OneOrbit genL 0 5 ∧ OneOrbit genL (swapFold.dmap 0) (swapFold.dmap 5) := by\n",
        "    ¬ OneOrbit genL 0 1 ∧ OneOrbit genL (swapFold.dmap 0) (swapFold.dmap 5) := by\n",
    ),
    (
        "M12_req_fixture_admitted_range",
        "    ¬ ReqMember baseR2L 0 5 ∧ ReqMember baseR2L (foldReq.dmap 0) (foldReq.dmap 5) := by\n",
        "    ¬ ReqMember baseR2L 0 1 ∧ ReqMember baseR2L (foldReq.dmap 0) (foldReq.dmap 5) := by\n",
    ),
    ("M13_orbit_cells_include_E6", "      [.E3, .E4] ∧\n", "      [.E3, .E4, .E6] ∧\n"),
    (
        "M14_e8_observable_class_count",
        "    primaryObservable .E8 = .requirementPattern := by\n",
        "    primaryObservable .E8 = .classCount := by\n",
    ),
    (
        "M15_demand_carried_wrong_image",
        "    ReadDemand ρ r i j ↔ ReadDemand ρ s (σ.dmap i) (σ.dmap j) := by\n",
        "    ReadDemand ρ r i j ↔ ReadDemand ρ s (σ.dmap i) (σ.dmap i) := by\n",
    ),
    (
        "M16_carried_flip_iff_other_reading",
        "theorem carried_flip_iff {ρ : Reading} : Carried ρ.flip ↔ Carried ρ :=\n",
        "theorem carried_flip_iff {ρ : Reading} : Carried ρ.flip ↔ Carried E1 :=\n",
    ),
    (
        "M17_E1_apart_not_invariant",
        concat!(
            "  apart := separable\n",
            "  same := collapsed\n",
        ),
        concat!(
            "  apart := fun _ a _ => a = 0\n",
            "  same := collapsed\n",
        ),
    ),
    (
        "M18_E3_apart_not_invariant",
        concat!(
            "  apart := fun r a b => ¬ OneOrbit r a b\n",
            "  same := OneOrbit\n",
        ),
        concat!(
            "  apart := fun _ a _ => a = 0\n",
            "  same := OneOrbit\n",
        ),
    ),
    (
        "M19_E4_same_not_invariant",
        concat!(
            "  apart := OneOrbit\n",
            "  same := fun r a b => ¬ OneOrbit r a b\n",
        ),
        concat!(
            "  apart := OneOrbit\n",
            "  same := fun _ a _ => a = 0\n",
        ),
    ),
    (
        "M20_E8_apart_not_invariant",
        concat!(
            "  apart := ReqMember\n",
            "  same := fun _ _ _ => False\n",
        ),
        concat!(
            "  apart := fun _ a _ => a = 0\n",
            "  same := fun _ _ _ => False\n",
        ),
    ),
    (
        "M21_ruleReading_E4_not_invariant",
        "  | .E4 => some E4\n",
        "  | .E4 => some (Reading.mk (fun _ a _ => a = 0) (fun _ _ _ => False))\n",
    ),
    (
        "M22_oneOrbit_trans_wrong_shape",
        concat!(
            "theorem oneOrbit_trans {r : RungRegime} {i j k : Nat}\n",
            "    (h₁ : OneOrbit r i j) (h₂ : OneOrbit r j k) : OneOrbit r i k := by\n",
        ),
        concat!(
            "theorem oneOrbit_trans {r : RungRegime} {i j k : Nat}\n",
            "    (h₁ : OneOrbit r i j) (h₂ : OneOrbit r k j) : OneOrbit r i k := by\n",
        ),
    ),
    (
        "M23_demand_of_readDemand_drops_order",
        concat!(
            "theorem demand_of_readDemand (S : Stake) (r : RungRegime) {i j : Nat} (h1 : i < j)\n",
            "    (h2 : j < r.data)",
        ),
        concat!(
            "theorem demand_of_readDemand (S : Stake) (r : RungRegime) {i j : Nat}\n",
            "    (h2 : j < r.data)",
        ),
    ),
    (
        "M24_demand_of_readDemand_drops_admitted",
        concat!(
            "theorem demand_of_readDemand (S : Stake) (r : RungRegime) {i j : Nat} (h1 : i < j)\n",
            "    (h2 : j < r.data)",
        ),
        "theorem demand_of_readDemand (S : Stake) (r : RungRegime) {i j : Nat} (h1 : i < j)",
    ),
    (
        "M25_allApart_becomes_free",
        "theorem allApart_demand_at_genL : Demand allApartStake genL 0 1 := by\n",
        "theorem allApart_demand_at_genL : Demand freeStake genL 0 1 := by\n",
    ),
    (
        "M26_readdemand_drops_same_case",
        "  (collapsed r i j ∧ ρ.apart r i j) ∨ (separable r i j ∧ ρ.same r i j)\n",
        "  (collapsed r i j ∧ ρ.apart r i j)\n",
    ),
    (
        "M27_orbit_first_fixture_wrong",
        "    OneOrbit rig 5 2 ∧ ¬ OneOrbit rig (rigFold.dmap 5) (rigFold.dmap 2) := by\n",
        "    OneOrbit rig 5 2 ∧ ¬ OneOrbit rig (rigFold.dmap 5) (rigFold.dmap 5) := by\n",
    ),
    (
        "M28_req_first_fixture_wrong",
        "    ¬ ReqMember baseR2L 5 0 ∧ ReqMember baseR2L (foldReq.dmap 5) (foldReq.dmap 0) := by\n",
        "    ¬ ReqMember baseR2L 1 0 ∧ ReqMember baseR2L (foldReq.dmap 5) (foldReq.dmap 0) := by\n",
    ),
    (
        "M29_readings_use_observables_E3",
        "(∀ r a b, E3.same r a b ↔ OneOrbit r a b)",
        "(∀ r a b, E3.same r a b ↔ ¬ OneOrbit r a b)",
    ),
];

fn cfg() -> lm::Config {
    lm::Config::lean(SOURCE, STEM)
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
        lm::assert_original_compiles(&cfg());
    }
}

#[test]
fn test_mutations_fail_to_compile() {
    if lm::enabled() {
        lm::assert_mutations_fail(&cfg(), MUTATIONS, 1);
    }
}
