//! Statement mutations of NoCloningStorage that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so that
//! the statement becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. The module imports GaussianIntQuantumReadout; each copy is compiled
//! with `lake env lean`, so the module itself need not be a build root. The counterexamples
//! come from fixtures.
//!
//! Every mutation names the declaration where the first compile error must land, and how its
//! falsity is shown:
//! * "decide": the first error is a `decide` failure in that declaration, so the kernel
//!   evaluated the mutated finite statement to false.
//! * "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with
//!   a counterexample; all refutations are appended to the unmutated module and must compile
//!   with no `sorry`. This shows the mutated statement is false, independently of why the
//!   mutated proof script stops.
//!
//! `tables_are_well_formed` needs no Lean and always runs. The three compiling tests run only
//! with `OMEGA_TEST_LEAN_MUTATIONS=1`; otherwise each prints a line beginning `skipped` and
//! passes. The tables were converted mechanically from the former tests/test_no_cloning_storage_mutations.py
//! (strings that file built from shared pieces are written out in full).

use checks_g07::lean_mutation::{StatementMutation, Suite};

const SUITE: Suite = Suite {
    source: "fm/lean/Math/WitnessedDifference/NoCloningStorage.lean",
    mutant_file: "NoCloningStorageMutant.lean",
    namespace_end: "end WitnessedDifference.NoCloningStorage",
    decl_keywords: &["theorem", "def", "abbrev", "example", "instance", "structure", "inductive", "@[reducible] def"],
    mutations: MUTATIONS,
    refutations: REFUTATIONS,
    truncate: false,
};

/// label, text to replace, replacement, declaration of the first error, kind
const MUTATIONS: &[StatementMutation] = &[
    (
        "M1_pair_overlap_wrong",
        "    ip psi50 phi34 = ⟨15, 0⟩ ∧",
        "    ip psi50 phi34 = ⟨16, 0⟩ ∧",
        "pair_50_34_values",
        "decide",
    ),
    (
        "M2_census_legacy_thirteen",
        "    ((List.range 64).filter subsetOK).length = 10 ∧",
        "    ((List.range 64).filter subsetOK).length = 13 ∧",
        "six_state_census",
        "decide",
    ),
    (
        "M3_z_storage_survivals_all_one",
        "surv zStorage .xm] = [4, 4, 2, 2] ∧",
        "surv zStorage .xm] = [4, 4, 4, 4] ∧",
        "z_storage_attains",
        "decide",
    ),
    (
        "M4_rotated_total_wrong",
        "    total rotatedStorage = 12 * 10 * 10 ∧",
        "    total rotatedStorage = 13 * 10 * 10 ∧",
        "rotated_storage_attains",
        "decide",
    ),
    (
        "M5_y_slacks_zero",
        "    yStorage.map (blochSlack 2) = [4, 4] := by",
        "    yStorage.map (blochSlack 2) = [0, 0] := by",
        "y_storage_margin",
        "decide",
    ),
    (
        "M6_bound_five_eighths",
        "    total L ≤ 6 * E * traceSum L := by",
        "    total L ≤ 5 * E * traceSum L := by",
        "storage_bound",
        "refute",
    ),
    (
        "M7_bound_drops_positivity",
        r#"(hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6"#,
        r#"(hσ : ∀ l ∈ L, l.qa + l.qd = E) :
    total L ≤ 6"#,
        "storage_bound",
        "refute",
    ),
    (
        "M8_bound_drops_effect_positivity_only",
        r#"(hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6"#,
        r#"(hpos : ∀ l ∈ L, PrepPSD l) :
    total L ≤ 6"#,
        "storage_bound",
        "refute",
    ),
    (
        "M9_bound_drops_preparation_trace",
        r#"    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6"#,
        r#"    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6"#,
        "storage_bound",
        "refute",
    ),
    (
        "M10_pair_drops_length",
        "theorem no_cloning_pair (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)",
        "theorem no_cloning_pair (ψ φ e : GVec) (U : GVec → GVec)",
        "no_cloning_pair",
        "refute",
    ),
    (
        "M11_pair_drops_first_clone",
        r#"    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ) :
    ip ψ φ = gzero ∨ ψ = φ := by"#,
        r#"    (hφ : U (tensor φ e) = tensor φ φ) :
    ip ψ φ = gzero ∨ ψ = φ := by"#,
        "no_cloning_pair",
        "refute",
    ),
    (
        "M12_pair_only_orthogonal",
        "    ip ψ φ = gzero ∨ ψ = φ := by",
        "    ip ψ φ = gzero := by",
        "no_cloning_pair",
        "refute",
    ),
    (
        "M13_gram_cases_drops_equal",
        "(h : gmul z z = gmul z m) : z = gzero ∨ z = m := by",
        "(h : gmul z z = gmul z m) : z = gzero := by",
        "gram_cases",
        "refute",
    ),
    (
        "M14_endpoint_drops_nonneg",
        "theorem le_square_endpoint (p q : Int) (h0 : 0 ≤ p) (h1 : p ≤ q)",
        "theorem le_square_endpoint (p q : Int) (h1 : p ≤ q)",
        "le_square_endpoint",
        "refute",
    ),
    (
        "M15_copy_drops_additivity",
        r#"theorem additive_copy_forced (L : V4 → V4) (hadd : ∀ u v, L (V4.add u v) = V4.add (L u) (L v))
"#,
        r#"theorem additive_copy_forced (L : V4 → V4)
"#,
        "additive_copy_forced",
        "refute",
    ),
    (
        "M16_xz_cloner_three_states",
        "    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "    ∀ s : XZ, s ≠ .xm → Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "no_additive_xz_cloner",
        "refute",
    ),
    (
        "M17_slack_drops_effect_positivity",
        "theorem slack_nonneg (E : Int) (l : Letter) (hF : EffectPSD l) (hσ : PrepPSD l)",
        "theorem slack_nonneg (E : Int) (l : Letter) (hσ : PrepPSD l)",
        "slack_nonneg",
        "refute",
    ),
    (
        "M18_identity_drops_trace_positive",
        r#"(hE : 0 < E)
    (htr : 0 < traceSum L) (hσ"#,
        r#"(hE : 0 < E)
    (hσ"#,
        "identity_storage_not_classical",
        "refute",
    ),
    (
        "M19_gram_drops_length",
        "theorem no_cloning_gram (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)",
        "theorem no_cloning_gram (ψ φ e : GVec) (U : GVec → GVec)",
        "no_cloning_gram",
        "refute",
    ),
    (
        "M20_scalar_drops_diagonal_gram",
        r#"    (α β : GaussianInt) (he : ip e e ≠ gzero)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)"#,
        r#"    (α β : GaussianInt) (he : ip e e ≠ gzero)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))"#,
        "no_cloning_up_to_scalar",
        "refute",
    ),
    (
        "M21_minus_projector_wrong",
        "  | .xm => ⟨1, -1, -1, 1⟩",
        "  | .xm => ⟨1, -1, -1, 2⟩",
        "xz_completeness_and_clone_defect",
        "decide",
    ),
    (
        "M22_gap_identity_factor_three",
        "    6 * E * traceSum L - total L = 2 * slackSum E L := by",
        "    6 * E * traceSum L - total L = 3 * slackSum E L := by",
        "storage_gap_identity",
        "refute",
    ),
    (
        "M23_bound_drops_preparation_positivity_only",
        r#"(hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :
    total L ≤ 6"#,
        r#"(hpos : ∀ l ∈ L, EffectPSD l) :
    total L ≤ 6"#,
        "storage_bound",
        "refute",
    ),
    (
        "M24_pair_drops_gram",
        r#"    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = tensor ψ ψ)"#,
        "    (hψ : U (tensor ψ e) = tensor ψ ψ)",
        "no_cloning_pair",
        "refute",
    ),
    (
        "M25_xz_cloner_drops_additivity",
        r#"    (∀ A B, Φ (M2.add A B) = M4.add (Φ A) (Φ B)) ∧
    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by"#,
        "    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "no_additive_xz_cloner",
        "refute",
    ),
    (
        "M26_slack_drops_determinant_only",
        "(hF : EffectPSD l) (hσ : PrepPSD l)",
        "(hF : 0 ≤ l.a ∧ 0 ≤ l.d) (hσ : PrepPSD l)",
        "slack_nonneg",
        "refute",
    ),
    (
        "M27_scalar_drops_nonzero_blank",
        r#"    (α β : GaussianInt) (he : ip e e ≠ gzero)
"#,
        r#"    (α β : GaussianInt)
"#,
        "no_cloning_up_to_scalar",
        "refute",
    ),
];

/// Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
const REFUTATIONS: &[(&str, &str)] = &[
    (
        "M6_bound_five_eighths",
        r#"
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l),
    total L ≤ 5 * E * traceSum L) : False :=
  absurd (H zStorage 1 (by decide) (by decide)) (by decide)
"#,
    ),
    (
        "M7_bound_drops_positivity",
        r#"
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E), total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badEffect 2 (by decide)) (by decide)
"#,
    ),
    (
        "M8_bound_drops_effect_positivity_only",
        r#"
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, PrepPSD l),
    total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badEffect 2 (by decide) (by decide)) (by decide)
"#,
    ),
    (
        "M9_bound_drops_preparation_trace",
        r#"
example (H : ∀ (L : List Letter) (E : Int)
    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l), total L ≤ 6 * E * traceSum L) : False :=
  absurd (H mixedTrace 1 (by decide)) (by decide)
"#,
    ),
    (
        "M23_bound_drops_preparation_positivity_only",
        r#"
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l),
    total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badPrep 1 (by decide) (by decide)) (by decide)
"#,
    ),
    (
        "M10_pair_drops_length",
        r#"
example (H : ∀ (ψ φ e : GVec) (U : GVec → GVec)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H [⟨1, 0⟩] [⟨1, 0⟩, ⟨0, 0⟩] [⟨1, 0⟩]
    (fun x => if x = [⟨1, 0⟩] then [⟨1, 0⟩] else [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M11_pair_drops_first_clone",
        r#"
example (H : ∀ (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hφ : U (tensor φ e) = tensor φ φ), ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H psi50 phi34 psi50 rfl
    (fun x => if x = tensor phi34 psi50 then tensor phi34 phi34
      else [⟨15, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M12_pair_only_orthogonal",
        r#"
example (H : ∀ (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero) : False :=
  absurd (H ket0 ket0 ket0 rfl (fun x => x) (fun _ _ _ _ => rfl) rfl rfl) (by decide)
"#,
    ),
    (
        "M24_pair_drops_gram",
        r#"
example (H : ∀ (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H psi50 phi34 psi50 rfl
    (fun x => if x = tensor psi50 psi50 then tensor psi50 psi50 else tensor phi34 phi34)
    (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M13_gram_cases_drops_equal",
        r#"
example (H : ∀ {z m : GaussianInt} (h : gmul z z = gmul z m), z = gzero) : False :=
  absurd (H (z := gone) (m := gone) rfl) (by decide)
"#,
    ),
    (
        "M14_endpoint_drops_nonneg",
        r#"
example (H : ∀ (p q : Int) (h1 : p ≤ q) (h : p * q ≤ p * p), p = 0 ∨ p = q) : False := by
  rcases H (-1) 0 (by decide) (by decide) with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M15_copy_drops_additivity",
        r#"
example (H : ∀ (L : V4 → V4) (h0 : L ket00 = ket00) (h1 : L ket10 = ket11),
    L plusBlank = ⟨1, 0, 0, 1⟩ ∧ ∀ c : Int, L plusBlank ≠ V4.scale c plusPlus) : False :=
  absurd (H (fun u => if u = ket10 then ket11 else if u = ket00 then ket00 else plusPlus)
    (by decide) (by decide)).1 (by decide)
"#,
    ),
    (
        "M16_xz_cloner_three_states",
        r#"
example (H : ¬ ∃ Φ : M2 → M4,
    (∀ A B, Φ (M2.add A B) = M4.add (Φ A) (Φ B)) ∧
    ∀ s : XZ, s ≠ .xm → Φ (proj2 s) = kron (proj2 s) (proj2 s)) : False :=
  H ⟨clone3, three_states_clonable.1, fun s hs => by
    cases s with
    | zp => exact three_states_clonable.2.1
    | zm => exact three_states_clonable.2.2.1
    | xp => exact three_states_clonable.2.2.2.1
    | xm => exact absurd rfl hs⟩
"#,
    ),
    (
        "M25_xz_cloner_drops_additivity",
        r#"
example (H : ¬ ∃ Φ : M2 → M4, ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s)) : False :=
  H ⟨fun A => kron A A, fun _ => rfl⟩
"#,
    ),
    (
        "M17_slack_drops_effect_positivity",
        r#"
example (H : ∀ (E : Int) (l : Letter) (hσ : PrepPSD l) (hE : l.qa + l.qd = E),
    0 ≤ blochSlack E l) : False :=
  absurd (H 2 ⟨0, 0, 1, 0, 1, 1, 1, 0⟩ (by decide) rfl) (by decide)
"#,
    ),
    (
        "M26_slack_drops_determinant_only",
        r#"
example (H : ∀ (E : Int) (l : Letter) (hF : 0 ≤ l.a ∧ 0 ≤ l.d) (hσ : PrepPSD l)
    (hE : l.qa + l.qd = E), 0 ≤ blochSlack E l) : False :=
  absurd (H 2 ⟨0, 0, 1, 0, 1, 1, 1, 0⟩ (by decide) (by decide) rfl) (by decide)
"#,
    ),
    (
        "M18_identity_drops_trace_positive",
        r#"
example (H : ∀ (L : List Letter) (E : Int) (hE : 0 < E) (hσ : ∀ l ∈ L, l.qa + l.qd = E)
    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l), total L ≠ 8 * E * traceSum L) : False :=
  H [] 1 (by decide) (by decide) (by decide) (by decide)
"#,
    ),
    (
        "M19_gram_drops_length",
        r#"
example (H : ∀ (ψ φ e : GVec) (U : GVec → GVec)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    gmul (ip ψ φ) (ip ψ φ) = gmul (ip ψ φ) (ip e e)) : False := by
  have h := H [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩]
    (fun x => if x = tensor [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩]
      then tensor [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
      else tensor [⟨1, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩])
    (by decide) (by decide) (by decide)
  exact absurd h (by decide)
"#,
    ),
    (
        "M20_scalar_drops_diagonal_gram",
        r#"
example (H : ∀ (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (α β : GaussianInt) (he : ip e e ≠ gzero)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))
    (hψ : U (tensor ψ e) = smul α (tensor ψ ψ)) (hφ : U (tensor φ e) = smul β (tensor φ φ)),
    gnorm (ip ψ φ) = 0 ∨ gnorm (ip ψ φ) = (ip ψ ψ).re * (ip φ φ).re) : False := by
  have h := H psi50 phi34 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] rfl
    (fun x => if x = tensor psi50 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
      then smul gone (tensor psi50 psi50) else smul gone (tensor phi34 phi34))
    gone gone (by decide) (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M27_scalar_drops_nonzero_blank",
        r#"
example (H : ∀ (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)
    (α β : GaussianInt)
    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)
    (hψ : U (tensor ψ e) = smul α (tensor ψ ψ)) (hφ : U (tensor φ e) = smul β (tensor φ φ)),
    gnorm (ip ψ φ) = 0 ∨ gnorm (ip ψ φ) = (ip ψ ψ).re * (ip φ φ).re) : False := by
  have h := H psi50 phi34 [] rfl (fun _ => smul gzero (tensor psi50 psi50)) gzero gzero
    (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
"#,
    ),
    (
        "M22_gap_identity_factor_three",
        r#"
example (H : ∀ (L : List Letter) (E : Int) (hσ : ∀ l ∈ L, l.qa + l.qd = E),
    6 * E * traceSum L - total L = 3 * slackSum E L) : False :=
  absurd (H yStorage 2 (by decide)) (by decide)
"#,
    ),
];

#[test]
fn tables_are_well_formed() {
    SUITE.assert_tables_well_formed();
}

#[test]
fn original_compiles() {
    SUITE.assert_original_compiles();
}

#[test]
fn refutations_compile() {
    SUITE.assert_refutations_compile();
}

#[test]
fn mutations_fail_at_the_mutated_statement() {
    SUITE.assert_mutations_fail_at_the_mutated_statement();
}
