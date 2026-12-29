//! Statement mutations of TsirelsonOperatorSOS that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so that
//! the statement becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. The module imports ComponentQuantum and OmegaCodex.Bridge; each copy
//! is compiled with `lake env lean`, so the module itself need not be a build root. The
//! counterexamples come from models of the module (the integers, `M2(Z)`, `M2(M2(Z))`,
//! `Z[sqrt 2]`).
//!
//! To keep the run short, each mutant is compiled on a copy of the module cut at the first
//! section header after the mutated text; nothing after that point can affect the first error.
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
//! passes. The tables were converted mechanically from the former tests/test_tsirelson_operator_sos_mutations.py
//! (strings that file built from shared pieces are written out in full).

use checks_g07::lean_mutation::{StatementMutation, Suite};

const SUITE: Suite = Suite {
    source: "fm/lean/Math/WitnessedDifference/TsirelsonOperatorSOS.lean",
    mutant_file: "TsirelsonOperatorSOSMutant.lean",
    namespace_end: "end WitnessedDifference.TsirelsonOperatorSOS",
    decl_keywords: &["theorem", "def", "abbrev", "example", "instance", "structure", "class", "@[reducible] def"],
    mutations: MUTATIONS,
    refutations: REFUTATIONS,
    truncate: true,
};

/// label, text to replace, replacement, declaration of the first error, kind
const MUTATIONS: &[StatementMutation] = &[
    (
        "M1_landau_value_three",
        "comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + 𝟙 := by",
        "landau_identity",
        "refute",
    ),
    (
        "M2_landau_commutator_sign",
        "chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + -(comm a0 a1 * comm b0 b1) = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "landau_identity",
        "refute",
    ),
    (
        "M3_landau_drops_involution",
        r#"theorem landau_identity {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01"#,
        r#"theorem landau_identity {a0 a1 b0 b1 : R}
    (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01"#,
        "landau_identity",
        "refute",
    ),
    (
        "M4_landau_drops_commutation",
        r#"theorem landau_identity {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c00 : a0 * b0 = b0 * a0) (c01"#,
        r#"theorem landau_identity {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (c01"#,
        "landau_identity",
        "refute",
    ),
    (
        "M5_certificate_sign_flipped",
        r#"    (𝟙 + -sosQ' a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)
"#,
        r#"    (𝟙 + sosQ' a0 a1 b0 b1) * (𝟙 + sosQ a0 a1 b0 b1)
"#,
        "chsh_sos_eight",
        "refute",
    ),
    (
        "M6_sqrt2_single_term",
        "      (s * chsh a0 a1 b0 b1 + s * chsh a0 a1 b0 b1) =",
        "      (s * chsh a0 a1 b0 b1) =",
        "chsh_sqrt2_sos",
        "refute",
    ),
    (
        "M7_cauchy_schwarz_drops_norm",
        "    w.φ x * w.φ x ≤ w.φ 𝟙 * w.φ (x * x) := by",
        "    w.φ x * w.φ x ≤ w.φ (x * x) := by",
        "cauchy_schwarz",
        "refute",
    ),
    (
        "M8_state_square_seven",
        "w.φ (chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1) ≤ 8 * w.φ 𝟙 := by",
        "w.φ (chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1) ≤ 7 * w.φ 𝟙 := by",
        "tsirelson_state_square",
        "refute",
    ),
    (
        "M9_state_value_unsquared_norm",
        "w.φ (chsh a0 a1 b0 b1) * w.φ (chsh a0 a1 b0 b1) ≤ 8 * (w.φ 𝟙 * w.φ 𝟙) := by",
        "w.φ (chsh a0 a1 b0 b1) * w.φ (chsh a0 a1 b0 b1) ≤ 8 * w.φ 𝟙 := by",
        "tsirelson_state_value",
        "refute",
    ),
    (
        "M10_pr_refusal_normalised",
        "(hpr : w.φ (chsh a0 a1 b0 b1) = 4 * w.φ 𝟙) : w.φ 𝟙 = 0 := by",
        "(hpr : w.φ (chsh a0 a1 b0 b1) = 4 * w.φ 𝟙) : w.φ 𝟙 = 1 := by",
        "pr_value_refused",
        "refute",
    ),
    (
        "M11_classical_value_zero",
        "    chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 2 ∨",
        "    chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 0 ∨",
        "classical_values",
        "decide",
    ),
    (
        "M12_pauli_square_not_tight",
        "= 8 * bellState.φ one ∧",
        "= 7 * bellState.φ one ∧",
        "pauli_square_tight",
        "decide",
    ),
    (
        "M13_zeta8_landau_constant",
        "(ZMat.sub (zScal 16) (ZMat.mul (ZMat.comm zA0 zA1) (ZMat.comm zB0h zB1h))) := by",
        "(ZMat.sub (zScal 8) (ZMat.mul (ZMat.comm zA0 zA1) (ZMat.comm zB0h zB1h))) := by",
        "zeta8_landau",
        "decide",
    ),
    (
        "M14_zeta8_sos_constant",
        "(ZMat.sub (zScal 16) (ZMat.smul (Z8.mul (Z8.ofInt 2) Z8.s2) zChsh2)) := by",
        "(ZMat.sub (zScal 15) (ZMat.smul (Z8.mul (Z8.ofInt 2) Z8.s2) zChsh2)) := by",
        "zeta8_sos",
        "decide",
    ),
    (
        "M15_zeta8_bell_eigenvalue",
        "Z8.mul (Z8.mul (Z8.ofInt 4) Z8.s2) (phiPlus i)) ∧",
        "Z8.mul (Z8.mul (Z8.ofInt 3) Z8.s2) (phiPlus i)) ∧",
        "zeta8_bell",
        "decide",
    ),
    (
        "M16_parallelogram_coefficient",
        "= 2 * dot n x x + 2 * dot n y y := by",
        "= dot n x x + 2 * dot n y y := by",
        "parallelogram",
        "refute",
    ),
    (
        "M17_quad_drops_parallelogram",
        "    (hpar : P + M = 2 * N0 + 2 * N1) : (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by",
        "    : (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by",
        "quad_tsirelson",
        "refute",
    ),
    (
        "M18_vector_bound_halved",
        "      4 * c * (dot n y0 y0 + dot n y1 y1) :=",
        "      2 * c * (dot n y0 y0 + dot n y1 y1) :=",
        "vector_tsirelson",
        "refute",
    ),
    (
        "M19_rational_value_wrong",
        "    plusφ rS5 = 28 ∧ plusφ one = 2 ∧",
        "    plusφ rS5 = 30 ∧ plusφ one = 2 ∧",
        "rational_instance",
        "decide",
    ),
    (
        "M20_tsirelson_sos_seven",
        r#"        star (𝟙 + -sosQ a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)) =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) := by"#,
        r#"        star (𝟙 + -sosQ a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)) =
      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + 𝟙) := by"#,
        "tsirelson_sos",
        "refute",
    ),
    (
        "M21_tsirelson_sos_drops_hermiticity",
        r#"theorem tsirelson_sos {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1"#,
        r#"theorem tsirelson_sos {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa1"#,
        "tsirelson_sos",
        "refute",
    ),
    (
        "M22_star_sos_words_fixes_p",
        "    star (𝟙 + sosP a0 a1 b0 b1) = 𝟙 + sosP' a0 a1 b0 b1 ∧",
        "    star (𝟙 + sosP a0 a1 b0 b1) = 𝟙 + sosP a0 a1 b0 b1 ∧",
        "star_sos_words",
        "refute",
    ),
    (
        "M23_star_chsh_drops_commutation",
        r#"theorem star_chsh {a0 a1 b0 b1 : R}
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01"#,
        r#"theorem star_chsh {a0 a1 b0 b1 : R}
    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)
    (c01"#,
        "star_chsh",
        "refute",
    ),
    (
        "M24_zeta8_settings_square",
        "ZMat.Eq (ZMat.mul zB0h zB0h) (zScal 4) ∧",
        "ZMat.Eq (ZMat.mul zB0h zB0h) (zScal 2) ∧",
        "zeta8_settings",
        "decide",
    ),
    (
        "M25_zeta8_sos_integral_constant",
        "(ZMat.sub (zScal 8) (ZMat.smul Z8.s2 zChsh2)) ∧",
        "(ZMat.sub (zScal 7) (ZMat.smul Z8.s2 zChsh2)) ∧",
        "zeta8_sos_integral",
        "decide",
    ),
    (
        "M26_zeta8_bridge_factor",
        "Z8.mul (Z8.mul (Z8.ofInt 2) Z8.s2) (Z8.ofInt (ComponentQuantum.chshBs",
        "Z8.mul (Z8.mul (Z8.ofInt 1) Z8.s2) (Z8.ofInt (ComponentQuantum.chshBs",
        "zeta8_bridge",
        "decide",
    ),
    (
        "M27_state_value_drops_hermiticity",
        r#"theorem tsirelson_state_value {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa0 : star a0 = a0) (sa1"#,
        r#"theorem tsirelson_state_value {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)
    (sa1"#,
        "tsirelson_state_value",
        "refute",
    ),
];

/// Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
const REFUTATIONS: &[(&str, &str)] = &[
    (
        "M1_landau_value_three",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1 =
      StarRingLaws.one + StarRingLaws.one + StarRingLaws.one) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M2_landau_commutator_sign",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      -(StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1) = (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) : False := by
  obtain ⟨h1, h2, h3, h4, _, _, _, _, h9, h10, h11, h12⟩ := pauli_settings
  have := H h1 h2 h3 h4 h9 h10 h11 h12
  exact absurd this (by decide)
"#,
    ),
    (
        "M3_landau_drops_involution",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1 =
      (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) :
    False :=
  non_involution_breaks_landau
    (H (R := Int) (a0 := 2) (a1 := 1) (b0 := 1) (b1 := 1) rfl rfl rfl rfl rfl rfl rfl)
"#,
    ),
    (
        "M4_landau_drops_commutation",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1 =
      (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := noncommuting_legs_break_landau
  exact h8 (H h1 h2 h3 h2 h4 h5 h6)
"#,
    ),
    (
        "M5_certificate_sign_flipped",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      ((StarRingLaws.one + StarRingLaws.sosP' a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) +
        (StarRingLaws.one + StarRingLaws.sosQ' a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosQ a0 a1 b0 b1)) =
      (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one)) + (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M6_sqrt2_single_term",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1) {s : R}
    (hs : s * s = StarRingLaws.one + StarRingLaws.one) (s0 : a0 * s = s * a0)
    (s1 : a1 * s = s * a1) (t0 : b0 * s = s * b0) (t1 : b1 * s = s * b1),
    StarRingLaws.sqrtV1 a0 a1 b0 s * StarRingLaws.sqrtV1 a0 a1 b0 s +
      StarRingLaws.sqrtV2 a0 a1 b1 s * StarRingLaws.sqrtV2 a0 a1 b1 s +
      (s * StarRingLaws.chsh a0 a1 b0 b1) = (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one)) + (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) : False := by
  have := H (R := OmegaCodex.Bridge.Rt2) (a0 := ⟨1, 0⟩) (a1 := ⟨1, 0⟩) (b0 := ⟨1, 0⟩)
    (b1 := ⟨1, 0⟩) (s := OmegaCodex.Bridge.sqrt2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
"#,
    ),
    (
        "M7_cauchy_schwarz_drops_norm",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] (w : StarRingLaws.IntState R) {x : R}
    (hx : StarRingLaws.star x = x), w.φ x * w.φ x ≤ w.φ (x * x)) : False := by
  have := H (⟨fun x => 3 * x, fun x y => Int.mul_add 3 x y,
      fun x => Int.mul_nonneg (by decide) (ComponentQuantum.sq_nonneg x)⟩ : StarRingLaws.IntState Int) (x := (1 : Int)) rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M8_state_square_seven",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] (w : StarRingLaws.IntState R) {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    w.φ (StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1) ≤
      7 * w.φ StarRingLaws.one) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := pauli_settings
  have := H bellState h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [pauli_square_tight.1, pauli_square_tight.2.1] at this
  exact absurd this (by decide)
"#,
    ),
    (
        "M9_state_value_unsquared_norm",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] (w : StarRingLaws.IntState R) {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    w.φ (StarRingLaws.chsh a0 a1 b0 b1) * w.φ (StarRingLaws.chsh a0 a1 b0 b1) ≤
      8 * w.φ StarRingLaws.one) : False := by
  have := H (⟨fun x => 3 * x, fun x y => Int.mul_add 3 x y,
      fun x => Int.mul_nonneg (by decide) (ComponentQuantum.sq_nonneg x)⟩ : StarRingLaws.IntState Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M10_pr_refusal_normalised",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] (w : StarRingLaws.IntState R) {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)
    (hpr : w.φ (StarRingLaws.chsh a0 a1 b0 b1) = 4 * w.φ StarRingLaws.one),
    w.φ StarRingLaws.one = 1) : False := by
  have := H (⟨fun _ => 0, fun _ _ => rfl, fun _ => Int.le_refl 0⟩ : StarRingLaws.IntState Int)
    (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M20_tsirelson_sos_seven",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R} (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one) (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1) (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.star (StarRingLaws.chsh a0 a1 b0 b1) * StarRingLaws.chsh a0 a1 b0 b1 +
      (StarRingLaws.star (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) +
        StarRingLaws.star (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1) *
          (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1)) =
      (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one)) + (StarRingLaws.one + StarRingLaws.one + StarRingLaws.one)) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
"#,
    ),
    (
        "M21_tsirelson_sos_drops_hermiticity",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R} (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1) (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.star (StarRingLaws.chsh a0 a1 b0 b1) * StarRingLaws.chsh a0 a1 b0 b1 +
      (StarRingLaws.star (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) +
        StarRingLaws.star (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1) *
          (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1)) = (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one)) + (StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))) : False := by
  obtain ⟨j1, _, j3, j4, j5, _, _⟩ := hermiticity_needed
  obtain ⟨_, h2, h3, h4, _, h6, h7, h8, _, _, h11, h12⟩ := pauli_settings
  exact j5 (H j1 h2 h3 h4 h6 h7 h8 j3 j4 h11 h12)
"#,
    ),
    (
        "M22_star_sos_words_fixes_p",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R} (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1) (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.star (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) =
        StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1 ∧
      StarRingLaws.star (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1) =
        StarRingLaws.one + -StarRingLaws.sosQ' a0 a1 b0 b1) : False := by
  obtain ⟨_, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, _, _⟩ := perm_settings
  exact absurd (H h5 h6 h7 h8 h9 h10 h11 h12).1 (by decide)
"#,
    ),
    (
        "M23_star_chsh_drops_commutation",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R} (sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)
    (c01 : a0 * b1 = b1 * a0) (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.star (StarRingLaws.chsh a0 a1 b0 b1) = StarRingLaws.chsh a0 a1 b0 b1) :
    False := by
  have := H (R := M2I) (a0 := pz) (a1 := StarRingLaws.one) (b0 := px) (b1 := StarRingLaws.one)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
"#,
    ),
    (
        "M27_state_value_drops_hermiticity",
        r#"
example (H : ∀ {R : Type} [StarRingLaws R] (w : StarRingLaws.IntState R) {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1) (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    w.φ (StarRingLaws.chsh a0 a1 b0 b1) * w.φ (StarRingLaws.chsh a0 a1 b0 b1) ≤
      8 * (w.φ StarRingLaws.one * w.φ StarRingLaws.one)) : False := by
  obtain ⟨j1, _, j3, j4, _, j6, j7⟩ := hermiticity_needed
  obtain ⟨_, h2, h3, h4, _, h6, h7, h8, _, _, h11, h12⟩ := pauli_settings
  have := H bellState j1 h2 h3 h4 h6 h7 h8 j3 j4 h11 h12
  rw [j6, j7] at this
  exact absurd this (by decide)
"#,
    ),
    (
        "M16_parallelogram_coefficient",
        r#"
example (H : ∀ (n : Nat) (x y : Nat → Int),
    dot n (vadd x y) (vadd x y) + dot n (vsub x y) (vsub x y) =
      dot n x x + 2 * dot n y y) : False := by
  have := H 1 (fun _ => 1) (fun _ => 0)
  exact absurd this (by decide)
"#,
    ),
    (
        "M17_quad_drops_parallelogram",
        r#"
example (H : ∀ (u w P M N0 N1 c : Int) (hu : u * u ≤ c * P) (hw : w * w ≤ c * M),
    (u + w) * (u + w) ≤ 4 * c * (N0 + N1)) : False :=
  parallelogram_needed (fun u w P M N0 N1 c hu hw => H u w P M N0 N1 c hu hw)
"#,
    ),
    (
        "M18_vector_bound_halved",
        r#"
example (H : ∀ (n : Nat) (y0 y1 f0 f1 : Nat → Int) (c : Int)
    (h0 : dot n f0 (vadd y0 y1) * dot n f0 (vadd y0 y1) ≤ c * dot n (vadd y0 y1) (vadd y0 y1))
    (h1 : dot n f1 (vsub y0 y1) * dot n f1 (vsub y0 y1) ≤ c * dot n (vsub y0 y1) (vsub y0 y1)),
    (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) *
        (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) ≤
      2 * c * (dot n y0 y0 + dot n y1 y1)) : False := by
  have := H 2 (vec2 1 0) (vec2 0 1) (vec2 1 1) (vec2 1 (-1)) 2 (by decide) (by decide)
  exact absurd this (by decide)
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
