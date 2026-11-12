"""Statement mutations of TsirelsonOperatorSOS that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ComponentQuantum and OmegaCodex.Bridge; each copy is compiled with
`lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a model of the module (the integers, `M2(Z)`, `M2(M2(Z))`,
  `Z[sqrt 2]`); all refutations are appended to the unmutated module and must compile with
  no `sorry`. This shows the mutated statement is false, independently of why the mutated
  proof script stops.

To keep the run short, each mutant is compiled on a copy of the module cut at the first
section header after the mutated text; nothing after that point can affect the first error.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/TsirelsonOperatorSOS.lean"

LANDAU_HEAD = (
    "theorem landau_identity {a0 a1 b0 b1 : R}\n"
    "    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)\n"
    "    (c00 : a0 * b0 = b0 * a0) (c01")

TSOS_TAIL = (
    "        star (𝟙 + -sosQ a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)) =\n"
    "      𝟙 + 𝟙 + (𝟙 + 𝟙) + (𝟙 + 𝟙 + (𝟙 + 𝟙)) := by")

TSOS_HEAD = (
    "theorem tsirelson_sos {a0 a1 b0 b1 : R}\n"
    "    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)\n"
    "    (sa0 : star a0 = a0) (sa1")

STAR_CHSH_HEAD = (
    "theorem star_chsh {a0 a1 b0 b1 : R}\n"
    "    (sa0 : star a0 = a0) (sa1 : star a1 = a1) (sb0 : star b0 = b0) (sb1 : star b1 = b1)\n"
    "    (c00 : a0 * b0 = b0 * a0) (c01")

STATE_VALUE_HEAD = (
    "theorem tsirelson_state_value {a0 a1 b0 b1 : R}\n"
    "    (ha0 : a0 * a0 = 𝟙) (ha1 : a1 * a1 = 𝟙) (hb0 : b0 * b0 = 𝟙) (hb1 : b1 * b1 = 𝟙)\n"
    "    (sa0 : star a0 = a0) (sa1")

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_landau_value_three": (
        "comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + 𝟙 := by",
        "landau_identity", "refute"),
    "M2_landau_commutator_sign": (
        "chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + comm a0 a1 * comm b0 b1 = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1 + -(comm a0 a1 * comm b0 b1) = 𝟙 + 𝟙 + (𝟙 + 𝟙) := by",
        "landau_identity", "refute"),
    "M3_landau_drops_involution": (
        LANDAU_HEAD,
        LANDAU_HEAD.replace("(ha0 : a0 * a0 = 𝟙) ", ""),
        "landau_identity", "refute"),
    "M4_landau_drops_commutation": (
        LANDAU_HEAD,
        LANDAU_HEAD.replace("(c00 : a0 * b0 = b0 * a0) ", ""),
        "landau_identity", "refute"),
    "M5_certificate_sign_flipped": (
        "    (𝟙 + -sosQ' a0 a1 b0 b1) * (𝟙 + -sosQ a0 a1 b0 b1)\n",
        "    (𝟙 + sosQ' a0 a1 b0 b1) * (𝟙 + sosQ a0 a1 b0 b1)\n",
        "chsh_sos_eight", "refute"),
    "M6_sqrt2_single_term": (
        "      (s * chsh a0 a1 b0 b1 + s * chsh a0 a1 b0 b1) =",
        "      (s * chsh a0 a1 b0 b1) =",
        "chsh_sqrt2_sos", "refute"),
    "M7_cauchy_schwarz_drops_norm": (
        "    w.φ x * w.φ x ≤ w.φ 𝟙 * w.φ (x * x) := by",
        "    w.φ x * w.φ x ≤ w.φ (x * x) := by",
        "cauchy_schwarz", "refute"),
    "M8_state_square_seven": (
        "w.φ (chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1) ≤ 8 * w.φ 𝟙 := by",
        "w.φ (chsh a0 a1 b0 b1 * chsh a0 a1 b0 b1) ≤ 7 * w.φ 𝟙 := by",
        "tsirelson_state_square", "refute"),
    "M9_state_value_unsquared_norm": (
        "w.φ (chsh a0 a1 b0 b1) * w.φ (chsh a0 a1 b0 b1) ≤ 8 * (w.φ 𝟙 * w.φ 𝟙) := by",
        "w.φ (chsh a0 a1 b0 b1) * w.φ (chsh a0 a1 b0 b1) ≤ 8 * w.φ 𝟙 := by",
        "tsirelson_state_value", "refute"),
    "M10_pr_refusal_normalised": (
        "(hpr : w.φ (chsh a0 a1 b0 b1) = 4 * w.φ 𝟙) : w.φ 𝟙 = 0 := by",
        "(hpr : w.φ (chsh a0 a1 b0 b1) = 4 * w.φ 𝟙) : w.φ 𝟙 = 1 := by",
        "pr_value_refused", "refute"),
    "M11_classical_value_zero": (
        "    chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 2 ∨",
        "    chsh (sgn a0) (sgn a1) (sgn b0) (sgn b1) = 0 ∨",
        "classical_values", "decide"),
    "M12_pauli_square_not_tight": (
        "= 8 * bellState.φ one ∧",
        "= 7 * bellState.φ one ∧",
        "pauli_square_tight", "decide"),
    "M13_zeta8_landau_constant": (
        "(ZMat.sub (zScal 16) (ZMat.mul (ZMat.comm zA0 zA1) (ZMat.comm zB0h zB1h))) := by",
        "(ZMat.sub (zScal 8) (ZMat.mul (ZMat.comm zA0 zA1) (ZMat.comm zB0h zB1h))) := by",
        "zeta8_landau", "decide"),
    "M14_zeta8_sos_constant": (
        "(ZMat.sub (zScal 16) (ZMat.smul (Z8.mul (Z8.ofInt 2) Z8.s2) zChsh2)) := by",
        "(ZMat.sub (zScal 15) (ZMat.smul (Z8.mul (Z8.ofInt 2) Z8.s2) zChsh2)) := by",
        "zeta8_sos", "decide"),
    "M15_zeta8_bell_eigenvalue": (
        "Z8.mul (Z8.mul (Z8.ofInt 4) Z8.s2) (phiPlus i)) ∧",
        "Z8.mul (Z8.mul (Z8.ofInt 3) Z8.s2) (phiPlus i)) ∧",
        "zeta8_bell", "decide"),
    "M16_parallelogram_coefficient": (
        "= 2 * dot n x x + 2 * dot n y y := by",
        "= dot n x x + 2 * dot n y y := by",
        "parallelogram", "refute"),
    "M17_quad_drops_parallelogram": (
        "    (hpar : P + M = 2 * N0 + 2 * N1) : (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by",
        "    : (u + w) * (u + w) ≤ 4 * c * (N0 + N1) := by",
        "quad_tsirelson", "refute"),
    "M18_vector_bound_halved": (
        "      4 * c * (dot n y0 y0 + dot n y1 y1) :=",
        "      2 * c * (dot n y0 y0 + dot n y1 y1) :=",
        "vector_tsirelson", "refute"),
    "M19_rational_value_wrong": (
        "    plusφ rS5 = 28 ∧ plusφ one = 2 ∧",
        "    plusφ rS5 = 30 ∧ plusφ one = 2 ∧",
        "rational_instance", "decide"),
    "M20_tsirelson_sos_seven": (
        TSOS_TAIL,
        TSOS_TAIL.replace("(𝟙 + 𝟙 + (𝟙 + 𝟙)) := by", "(𝟙 + 𝟙 + 𝟙) := by"),
        "tsirelson_sos", "refute"),
    "M21_tsirelson_sos_drops_hermiticity": (
        TSOS_HEAD,
        TSOS_HEAD.replace("(sa0 : star a0 = a0) ", ""),
        "tsirelson_sos", "refute"),
    "M22_star_sos_words_fixes_p": (
        "    star (𝟙 + sosP a0 a1 b0 b1) = 𝟙 + sosP' a0 a1 b0 b1 ∧",
        "    star (𝟙 + sosP a0 a1 b0 b1) = 𝟙 + sosP a0 a1 b0 b1 ∧",
        "star_sos_words", "refute"),
    "M23_star_chsh_drops_commutation": (
        STAR_CHSH_HEAD,
        STAR_CHSH_HEAD.replace("(c00 : a0 * b0 = b0 * a0) ", ""),
        "star_chsh", "refute"),
    "M24_zeta8_settings_square": (
        "ZMat.Eq (ZMat.mul zB0h zB0h) (zScal 4) ∧",
        "ZMat.Eq (ZMat.mul zB0h zB0h) (zScal 2) ∧",
        "zeta8_settings", "decide"),
    "M25_zeta8_sos_integral_constant": (
        "(ZMat.sub (zScal 8) (ZMat.smul Z8.s2 zChsh2)) ∧",
        "(ZMat.sub (zScal 7) (ZMat.smul Z8.s2 zChsh2)) ∧",
        "zeta8_sos_integral", "decide"),
    "M26_zeta8_bridge_factor": (
        "Z8.mul (Z8.mul (Z8.ofInt 2) Z8.s2) (Z8.ofInt (ComponentQuantum.chshBs",
        "Z8.mul (Z8.mul (Z8.ofInt 1) Z8.s2) (Z8.ofInt (ComponentQuantum.chshBs",
        "zeta8_bridge", "decide"),
    "M27_state_value_drops_hermiticity": (
        STATE_VALUE_HEAD,
        STATE_VALUE_HEAD.replace("(sa0 : star a0 = a0) ", ""),
        "tsirelson_state_value", "refute"),
}

SETTINGS = """{R : Type} [StarRingLaws R] {a0 a1 b0 b1 : R}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)"""

HERM = """(sa0 : StarRingLaws.star a0 = a0) (sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)"""

FOUR = "(StarRingLaws.one + StarRingLaws.one + (StarRingLaws.one + StarRingLaws.one))"

# `3 · id` and `0` as integer states on the commutative model.
TRIPLE = """(⟨fun x => 3 * x, fun x y => Int.mul_add 3 x y,
      fun x => Int.mul_nonneg (by decide) (ComponentQuantum.sq_nonneg x)⟩ : StarRingLaws.IntState Int)"""

HERM_NO_A0 = """(sa1 : StarRingLaws.star a1 = a1)
    (sb0 : StarRingLaws.star b0 = b0) (sb1 : StarRingLaws.star b1 = b1)"""

COMMS = """(c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)"""

INVS = """(ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)"""

SOS_LHS = """StarRingLaws.star (StarRingLaws.chsh a0 a1 b0 b1) * StarRingLaws.chsh a0 a1 b0 b1 +
      (StarRingLaws.star (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) +
        StarRingLaws.star (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1) *
          (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1))"""

REFUTATIONS = {
    "M1_landau_value_three": f"""
example (H : ∀ {SETTINGS},
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1 =
      StarRingLaws.one + StarRingLaws.one + StarRingLaws.one) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
""",
    "M2_landau_commutator_sign": f"""
example (H : ∀ {SETTINGS},
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      -(StarRingLaws.comm a0 a1 * StarRingLaws.comm b0 b1) = {FOUR}) : False := by
  obtain ⟨h1, h2, h3, h4, _, _, _, _, h9, h10, h11, h12⟩ := pauli_settings
  have := H h1 h2 h3 h4 h9 h10 h11 h12
  exact absurd this (by decide)
""",
    "M3_landau_drops_involution": """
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
""",
    "M4_landau_drops_commutation": """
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
""",
    "M5_certificate_sign_flipped": f"""
example (H : ∀ {SETTINGS},
    StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1 +
      ((StarRingLaws.one + StarRingLaws.sosP' a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) +
        (StarRingLaws.one + StarRingLaws.sosQ' a0 a1 b0 b1) *
          (StarRingLaws.one + StarRingLaws.sosQ a0 a1 b0 b1)) =
      {FOUR} + {FOUR}) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
""",
    "M6_sqrt2_single_term": f"""
example (H : ∀ {SETTINGS} {{s : R}}
    (hs : s * s = StarRingLaws.one + StarRingLaws.one) (s0 : a0 * s = s * a0)
    (s1 : a1 * s = s * a1) (t0 : b0 * s = s * b0) (t1 : b1 * s = s * b1),
    StarRingLaws.sqrtV1 a0 a1 b0 s * StarRingLaws.sqrtV1 a0 a1 b0 s +
      StarRingLaws.sqrtV2 a0 a1 b1 s * StarRingLaws.sqrtV2 a0 a1 b1 s +
      (s * StarRingLaws.chsh a0 a1 b0 b1) = {FOUR} + {FOUR}) : False := by
  have := H (R := OmegaCodex.Bridge.Rt2) (a0 := ⟨1, 0⟩) (a1 := ⟨1, 0⟩) (b0 := ⟨1, 0⟩)
    (b1 := ⟨1, 0⟩) (s := OmegaCodex.Bridge.sqrt2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M7_cauchy_schwarz_drops_norm": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] (w : StarRingLaws.IntState R) {{x : R}}
    (hx : StarRingLaws.star x = x), w.φ x * w.φ x ≤ w.φ (x * x)) : False := by
  have := H {TRIPLE} (x := (1 : Int)) rfl
  exact absurd this (by decide)
""",
    "M8_state_square_seven": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] (w : StarRingLaws.IntState R) {{a0 a1 b0 b1 : R}}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    {HERM}
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    w.φ (StarRingLaws.chsh a0 a1 b0 b1 * StarRingLaws.chsh a0 a1 b0 b1) ≤
      7 * w.φ StarRingLaws.one) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := pauli_settings
  have := H bellState h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [pauli_square_tight.1, pauli_square_tight.2.1] at this
  exact absurd this (by decide)
""",
    "M9_state_value_unsquared_norm": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] (w : StarRingLaws.IntState R) {{a0 a1 b0 b1 : R}}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    {HERM}
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    w.φ (StarRingLaws.chsh a0 a1 b0 b1) * w.φ (StarRingLaws.chsh a0 a1 b0 b1) ≤
      8 * w.φ StarRingLaws.one) : False := by
  have := H {TRIPLE} (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
""",
    "M10_pr_refusal_normalised": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] (w : StarRingLaws.IntState R) {{a0 a1 b0 b1 : R}}
    (ha0 : a0 * a0 = StarRingLaws.one) (ha1 : a1 * a1 = StarRingLaws.one)
    (hb0 : b0 * b0 = StarRingLaws.one) (hb1 : b1 * b1 = StarRingLaws.one)
    {HERM}
    (c00 : a0 * b0 = b0 * a0) (c01 : a0 * b1 = b1 * a0)
    (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1)
    (hpr : w.φ (StarRingLaws.chsh a0 a1 b0 b1) = 4 * w.φ StarRingLaws.one),
    w.φ StarRingLaws.one = 1) : False := by
  have := H (⟨fun _ => 0, fun _ _ => rfl, fun _ => Int.le_refl 0⟩ : StarRingLaws.IntState Int)
    (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
""",
    "M20_tsirelson_sos_seven": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] {{a0 a1 b0 b1 : R}} {INVS} {HERM} {COMMS},
    {SOS_LHS} =
      {FOUR} + (StarRingLaws.one + StarRingLaws.one + StarRingLaws.one)) : False := by
  have := H (R := Int) (a0 := 1) (a1 := 1) (b0 := 1) (b1 := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact absurd this (by decide)
""",
    "M21_tsirelson_sos_drops_hermiticity": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] {{a0 a1 b0 b1 : R}} {INVS} {HERM_NO_A0} {COMMS},
    {SOS_LHS} = {FOUR} + {FOUR}) : False := by
  obtain ⟨j1, _, j3, j4, j5, _, _⟩ := hermiticity_needed
  obtain ⟨_, h2, h3, h4, _, h6, h7, h8, _, _, h11, h12⟩ := pauli_settings
  exact j5 (H j1 h2 h3 h4 h6 h7 h8 j3 j4 h11 h12)
""",
    "M22_star_sos_words_fixes_p": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] {{a0 a1 b0 b1 : R}} {HERM} {COMMS},
    StarRingLaws.star (StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1) =
        StarRingLaws.one + StarRingLaws.sosP a0 a1 b0 b1 ∧
      StarRingLaws.star (StarRingLaws.one + -StarRingLaws.sosQ a0 a1 b0 b1) =
        StarRingLaws.one + -StarRingLaws.sosQ' a0 a1 b0 b1) : False := by
  obtain ⟨_, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, _, _⟩ := perm_settings
  exact absurd (H h5 h6 h7 h8 h9 h10 h11 h12).1 (by decide)
""",
    "M23_star_chsh_drops_commutation": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] {{a0 a1 b0 b1 : R}} {HERM}
    (c01 : a0 * b1 = b1 * a0) (c10 : a1 * b0 = b0 * a1) (c11 : a1 * b1 = b1 * a1),
    StarRingLaws.star (StarRingLaws.chsh a0 a1 b0 b1) = StarRingLaws.chsh a0 a1 b0 b1) :
    False := by
  have := H (R := M2I) (a0 := pz) (a1 := StarRingLaws.one) (b0 := px) (b1 := StarRingLaws.one)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M27_state_value_drops_hermiticity": f"""
example (H : ∀ {{R : Type}} [StarRingLaws R] (w : StarRingLaws.IntState R) {{a0 a1 b0 b1 : R}}
    {INVS} {HERM_NO_A0} {COMMS},
    w.φ (StarRingLaws.chsh a0 a1 b0 b1) * w.φ (StarRingLaws.chsh a0 a1 b0 b1) ≤
      8 * (w.φ StarRingLaws.one * w.φ StarRingLaws.one)) : False := by
  obtain ⟨j1, _, j3, j4, _, j6, j7⟩ := hermiticity_needed
  obtain ⟨_, h2, h3, h4, _, h6, h7, h8, _, _, h11, h12⟩ := pauli_settings
  have := H bellState j1 h2 h3 h4 h6 h7 h8 j3 j4 h11 h12
  rw [j6, j7] at this
  exact absurd this (by decide)
""",
    "M16_parallelogram_coefficient": """
example (H : ∀ (n : Nat) (x y : Nat → Int),
    dot n (vadd x y) (vadd x y) + dot n (vsub x y) (vsub x y) =
      dot n x x + 2 * dot n y y) : False := by
  have := H 1 (fun _ => 1) (fun _ => 0)
  exact absurd this (by decide)
""",
    "M17_quad_drops_parallelogram": """
example (H : ∀ (u w P M N0 N1 c : Int) (hu : u * u ≤ c * P) (hw : w * w ≤ c * M),
    (u + w) * (u + w) ≤ 4 * c * (N0 + N1)) : False :=
  parallelogram_needed (fun u w P M N0 N1 c hu hw => H u w P M N0 N1 c hu hw)
""",
    "M18_vector_bound_halved": """
example (H : ∀ (n : Nat) (y0 y1 f0 f1 : Nat → Int) (c : Int)
    (h0 : dot n f0 (vadd y0 y1) * dot n f0 (vadd y0 y1) ≤ c * dot n (vadd y0 y1) (vadd y0 y1))
    (h1 : dot n f1 (vsub y0 y1) * dot n f1 (vsub y0 y1) ≤ c * dot n (vsub y0 y1) (vsub y0 y1)),
    (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) *
        (dot n f0 (vadd y0 y1) + dot n f1 (vsub y0 y1)) ≤
      2 * c * (dot n y0 y0 + dot n y1 y1)) : False := by
  have := H 2 (vec2 1 0) (vec2 0 1) (vec2 1 1) (vec2 1 (-1)) 2 (by decide) (by decide)
  exact absurd this (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|class|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class TsirelsonOperatorSOSMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.TsirelsonOperatorSOS"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self._truncated(old).replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _truncated(self, old):
        """The module up to the first section header after `old`."""
        cut = self.original.find("\n/-! ## ", self.original.index(old) + len(old))
        return self.original if cut < 0 else self.original[:cut + 1]

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "TsirelsonOperatorSOSMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
