//! Statement mutations of PrimitivePassage that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports PrimitiveDifference; each mutant is compiled with `lake env lean`,
//! so the library build of PrimitiveDifference must exist.
//!
//! The compiles run only with OMEGA_TEST_LEAN_MUTATIONS=1; without it those tests print a
//! note and do nothing. The checks marked "needs no compiler" always run.

use checks_g08::lean_mutation as lm;

const SOURCE: &str = "fm/lean/WitnessedDifference/PrimitivePassage.lean";
const STEM: &str = "PrimitivePassage";

/// (label, original text, mutated text)
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_obs_gates_both_false",
        "(declaredP s || zeroDeclP s i j) = true",
        "(declaredP s && zeroDeclP s i j) = true",
    ),
    (
        "M2_gate4_convention_flipped",
        concat!(
            "| none => true\n",
            "  | some cols => zeroP cols i j",
        ),
        concat!(
            "| none => false\n",
            "  | some cols => zeroP cols i j",
        ),
    ),
    (
        "M3_protect_without_retention",
        "else if (decide ((i, j) ∈ s.wit)) && !(decide ((i, j) ∈ s.prot)) then",
        "else if !(decide ((i, j) ∈ s.prot)) then",
    ),
    (
        "M4_extension_drops_distinct",
        concat!(
            "(hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :\n",
            "    [i] ∈",
        ),
        concat!(
            "(hobst : obstP s i j = true) (hi : i < s.occ.length) :\n",
            "    [i] ∈",
        ),
    ),
    (
        "M5_extension_drops_bounds",
        concat!(
            "(hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :\n",
            "    [i] ∈",
        ),
        concat!(
            "(hobst : obstP s i j = true) (hij : i ≠ j) :\n",
            "    [i] ∈",
        ),
    ),
    (
        "M6_resolves_drops_live",
        "(hlic : s.licensed = true) (hbud : 0 < s.budget) (hh : s.halted = false) :",
        "(hlic : s.licensed = true) (hbud : 0 < s.budget) :",
    ),
    (
        "M7_policies_agree_at_named_state",
        concat!(
            "obstEmptyObs preRetainedObstructed 0 1 = true ∧\n",
            "      obstP preRetainedObstructed 0 1 = false",
        ),
        concat!(
            "obstEmptyObs preRetainedObstructed 0 1 = true ∧\n",
            "      obstP preRetainedObstructed 0 1 = true",
        ),
    ),
    (
        "M8_no_zero_history_unfunded",
        "def histNoZero : List PEvent := histAll ++ [.setBudget 1, .addCol [0]]",
        "def histNoZero : List PEvent := histAll ++ [.addCol [0]]",
    ),
    (
        "M9_refine_losing_separation_accepted",
        "refineOk refineFixture [0] 1 = false",
        "refineOk refineFixture [0] 1 = true",
    ),
    (
        "M10_unlicensed_block_enabled",
        "enabledP (step unlicensedFixture (.setBudget 1)) (.addCol [0]) = false",
        "enabledP (step unlicensedFixture (.setBudget 1)) (.addCol [0]) = true",
    ),
    (
        "M11_self_assertion_enabled",
        "enabledP availabilityFixture (.assertWit 0 0) = false",
        "enabledP availabilityFixture (.assertWit 0 0) = true",
    ),
    (
        "M12_licensed_state_never_extends",
        "(h : s.licensed = false) : step s (.addCol c) = s",
        "(h : s.licensed = true) : step s (.addCol c) = s",
    ),
    (
        "M13_factors_drop_declaration_gate",
        "(retainedP s i j && protectedP s i j && declaredP s && zeroDeclP s i j) := by",
        "(retainedP s i j && protectedP s i j && zeroDeclP s i j) := by",
    ),
    (
        "M14_two_rule_drops_distinct",
        concat!(
            "(hobst : obstP s i j = true) (hij : i ≠ j) (hi : i < s.occ.length) :\n",
            "    repairFamily",
        ),
        concat!(
            "(hobst : obstP s i j = true) (hi : i < s.occ.length) :\n",
            "    repairFamily",
        ),
    ),
    (
        "M15_assertion_guard_allows_diagonal",
        "(i != j) && (decide (i < s.occ.length))",
        "(decide (i < s.occ.length))",
    ),
    (
        "M16_retention_of_asserted_pair_inert",
        concat!(
            "(h : (i, j) ∉ s.asserted) :\n",
            "    step s (.admitWit i j) = s",
        ),
        concat!(
            "(h : (i, j) ∈ s.asserted) :\n",
            "    step s (.admitWit i j) = s",
        ),
    ),
    (
        "M17_unlicensed_family_reordered",
        "[[.setBudget 1, .addCol [0]], [.setBudget 1, .addCol [1]]]",
        "[[.setBudget 1, .addCol [1]], [.setBudget 1, .addCol [0]]]",
    ),
    (
        "M18_obstruction_without_protection",
        concat!(
            "theorem gates_of_obst (s : PState) (i j : Nat) (h : obstP s i j = true) :\n",
            "    retainedP s i j = true ∧ protectedP s i j = true",
        ),
        concat!(
            "theorem gates_of_obst (s : PState) (i j : Nat) (h : obstP s i j = true) :\n",
            "    retainedP s i j = true ∧ protectedP s i j = false",
        ),
    ),
    (
        "M19_refusal_marks_terminal",
        "(step s (.refuse i j)).halted = s.halted",
        "(step s (.refuse i j)).halted = true",
    ),
    (
        "R1_retention_witness_retained",
        "{ occ := [0, 1], asserted := [(0, 1)], wit := [], prot := [(0, 1)],",
        "{ occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],",
    ),
    (
        "R2_retention_entailed_from_any_start",
        concat!(
            "theorem retention_gate_entailed_on_reachable (h : List PEvent) (i j : Nat)\n",
            "    (hp : protectedP (replayP h genesisP) i j = true) :\n",
            "    retainedP (replayP h genesisP) i j = true",
        ),
        concat!(
            "theorem retention_gate_entailed_on_reachable (s : PState) (h : List PEvent) (i j : Nat)\n",
            "    (hp : protectedP (replayP h s) i j = true) :\n",
            "    retainedP (replayP h s) i j = true",
        ),
    ),
    (
        "R6_gate_zero_witness_unseparated",
        concat!(
            "obs := some [[0]], budget := 0, licensed := true, refusals := [], halted := false }\n",
            "\n",
            "def gateWitnessNoDeclaration",
        ),
        concat!(
            "obs := some [[0, 1]], budget := 0, licensed := true, refusals := [], halted := false }\n",
            "\n",
            "def gateWitnessNoDeclaration",
        ),
    ),
    (
        "R7_no_protection_history_protects",
        concat!(
            "def histNoProtection : List PEvent :=\n",
            "  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .declareObs]",
        ),
        concat!(
            "def histNoProtection : List PEvent :=\n",
            "  [.admitOcc 0, .admitOcc 1, .assertWit 0 1, .admitWit 0 1, .protect 0 1, .declareObs]",
        ),
    ),
    (
        "R8_occurrence_relation_irreflexive",
        "OmegaCodex.PrimitiveDifference.Irrefl (assertedRel (replayP h genesisP)) :=",
        "OmegaCodex.PrimitiveDifference.Irrefl (fun x (_ : Nat) => x ∈ (replayP h genesisP).occ) :=",
    ),
    (
        "M20_gate_protection_witness_protected",
        concat!(
            "wit := [(0, 1)], prot := [],\n",
            "    obs := some [], budget := 0",
        ),
        concat!(
            "wit := [(0, 1)], prot := [(0, 1)],\n",
            "    obs := some [], budget := 0",
        ),
    ),
    (
        "M21_gate_declared_witness_declared",
        concat!(
            "def gateWitnessNoDeclaration : PState :=\n",
            "  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],\n",
            "    obs := none",
        ),
        concat!(
            "def gateWitnessNoDeclaration : PState :=\n",
            "  { occ := [0, 1], asserted := [(0, 1)], wit := [(0, 1)], prot := [(0, 1)],\n",
            "    obs := some []",
        ),
    ),
    (
        "M22_table_gate4_holds_at_no_zero",
        "zeroDeclP gateWitnessNoZero 0 1 = false",
        "zeroDeclP gateWitnessNoZero 0 1 = true",
    ),
    (
        "M23_exhaustion_drops_acceptance",
        concat!(
            "(v : List Nat) (p : Nat) (hok : refineOk s v p = true) :\n",
            "    sepP",
        ),
        concat!(
            "(v : List Nat) (p : Nat) (hp : p < s.occ.length) :\n",
            "    sepP",
        ),
    ),
];

fn cfg() -> lm::Config {
    lm::Config::lake(SOURCE, STEM, None)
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
