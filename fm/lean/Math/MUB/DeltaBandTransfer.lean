import GlobalGapWitness
import ReflectedSlices
import ForcedRay

/-!
# MUB.DeltaBandTransfer (`NEXT-W-1`, `ROUTE-QUANTITATIVE-LANDING`)

Exact rational perturbation stability and `δ`-band local-exclusion bridge for MUB(6),
synthesizing and proving the sharp radial-phase bounds needed to lift exact-flat
ray-cover / bipartite 6-clique exclusion certificates into
`GlobalGapWitness.QuantitativeLandingTerms.local_exclusion`:

1. **Exact flat projection** `flatProj` and dephased projection `dephasedFlatProj` for any
   `δ`-nearly-flat vector `v : Fin 6 → ℂ` (`0 ≤ δ < 1/6`, `|‖v r‖² - 1/6| ≤ δ`).
2. **Sharp `L²` radial deviation bounds (zero square roots)**:
   - `flatProj_l2_sq_le`: `∑ r, ‖v r - flatProj v r‖² ≤ (6 δ)²` for all `0 ≤ δ < 1/6`.
   - `flatProj_l2_sq_le_sharp`: `∑ r, ‖v r - flatProj v r‖² ≤ (4 δ)²` for `0 ≤ δ ≤ 1/8`.
3. **Exact weighted-sum pairwise inner-product perturbation (zero `δ²` term!)**:
   - `vecInner_flatProj_pair_sub_norm_le`: for any two `δ`-nearly-flat vectors `v, v'`,
     `‖⟨flatProj v, flatProj v'⟩ - ⟨v, v'⟩‖ ≤ 6 δ`.
   - `vecInner_flatProj_ortho_norm_le`: exact orthogonality `⟨v, v'⟩ = 0` forces
     `‖⟨flatProj v, flatProj v'⟩‖ ≤ 6 δ` and `|⟨flatProj v, flatProj v'⟩|² ≤ 36 δ²`.
   - `normSq_vecInner_flatProj_pair_diff`: for unit `δ`-nearly-flat `v, v'`,
     `||⟨flatProj v, flatProj v'⟩|² - |⟨v, v'⟩|²| ≤ 12 δ`.
   - `normSq_vecInner_unit_flatProj_diff` / `_sharp`: for ANY unit `u` (no flatness assumed)
     and `δ`-nearly-flat unit `v`, `||⟨u, flatProj v⟩|² - |⟨u, v⟩|²| ≤ 12 δ` (and `≤ 8 δ`
     for `δ ≤ 1/8`).
4. **Quantitative `δ`-band local exclusion & original-index witness (`DeltaBandCoverCert`)**:
   - `local_exclusion_of_deltaBandCoverCert`: matches `QuantitativeLandingTerms.local_exclusion`
     for arbitrary `r < s : Fin 4` at exact rational threshold
     `13 δ ≤ γH`, `6 δ ≤ γOrth`, `13 δ ≤ γCross` (or `9 δ ≤ γH` when `δ ≤ 1/8`).
   - `indexed_witness_of_deltaBandCoverCert`: returns original indices `(r < s, i, j)` violating `δ`.
   - `globalGapWitness_of_deltaBandLanding`: composes with `globalGapWitness_of_quantitativeLanding`.
5. **Integer `Span` clearance bridge & concrete `ReflectedSlices` `δ`-band corner-box exclusion**:
   - `normSq_margin_of_span_misses`: converts integer `Span.misses (6 S⁴ - M) (6 S⁴ + M)` into
     `| |⟨(scale H)_c, w⟩|² - 1/6 | > M / (36 S⁴)`.
   - `slice_collar_excludes_corner_box_delta`: concrete kernel-verified (`decide +kernel`)
     `δ`-band exclusion on the reflected tile corner box `[0, 1/64]^5` for all `0 ≤ δ ≤ 1 / 144`.

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`, zero `opaque`, and zero custom axioms.
-/

namespace MUB

open scoped BigOperators ComplexConjugate
open MUBN6Full

set_option maxHeartbeats 800000

noncomputable section

-- ============================================================================
-- Section 1: Inner Product, Flat Projection, and Dephasing
-- ============================================================================

/-- Standard sesquilinear inner product `∑ r, star (u r) * v r` on `ℂ⁶`. -/
def vecInner (u v : Coord → ℂ) : ℂ :=
  ∑ r : Coord, star (u r) * v r

/-- Unit Euclidean norm predicate on `ℂ⁶`. -/
def IsUnitVec (u : Coord → ℂ) : Prop :=
  ∑ r : Coord, Complex.normSq (u r) = 1

/-- `δ`-nearly-flat coordinate magnitude predicate `∀ r, |‖v r‖² - 1/6| ≤ δ`. -/
def IsDeltaFlat (δ : ℝ) (v : Coord → ℂ) : Prop :=
  ∀ r : Coord, |Complex.normSq (v r) - (1 : ℝ) / 6| ≤ δ

/-- Exact flat projection `w r = (1/√6) * (v r / |v r|)`. -/
def flatProj (v : Coord → ℂ) : Coord → ℂ :=
  fun r => (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (v r / ((Real.sqrt (Complex.normSq (v r)) : ℝ) : ℂ))

/-- Unit phase factor sending coordinate `0` of an exact flat vector to `1 / √6`. -/
def dephasePhase (w : Coord → ℂ) : ℂ :=
  star (w 0) * ((Real.sqrt 6 : ℝ) : ℂ)

/-- Dephased exact flat projection `w̃ r = dephasePhase (flatProj v) * flatProj v r`. -/
def dephasedFlatProj (v : Coord → ℂ) : Coord → ℂ :=
  fun r => dephasePhase (flatProj v) * flatProj v r

private lemma sqrt6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt6_sq : (Real.sqrt 6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private lemma normSq_pos_of_deltaFlat {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (r : Coord) :
    0 < Complex.normSq (v r) := by
  have hr := (abs_le.mp (hv r)).1
  linarith

theorem flatProj_normSq {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (r : Coord) :
    Complex.normSq (flatProj v r) = (1 : ℝ) / 6 := by
  have hpos : 0 < Complex.normSq (v r) := normSq_pos_of_deltaFlat hδlt hv r
  have hsq : Real.sqrt (Complex.normSq (v r)) ^ 2 = Complex.normSq (v r) :=
    Real.sq_sqrt hpos.le
  dsimp [flatProj]
  rw [map_mul, map_inv₀, map_div₀, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hrr : Real.sqrt (Complex.normSq (v r)) * Real.sqrt (Complex.normSq (v r)) =
      Complex.normSq (v r) := Real.mul_self_sqrt hpos.le
  rw [h6, hrr, div_self hpos.ne', mul_one, one_div]

theorem flatProj_isUnit {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) :
    IsUnitVec (flatProj v) := by
  dsimp [IsUnitVec]
  calc
    ∑ r : Coord, Complex.normSq (flatProj v r)
        = ∑ _r : Coord, ((1 : ℝ) / 6) :=
          Finset.sum_congr rfl fun r _ => flatProj_normSq hδlt hv r
    _ = 1 := by simp

theorem vec_eq_scale_flatProj {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (r : Coord) :
    v r = ((Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) : ℝ) : ℂ) * flatProj v r := by
  have hpos : 0 < Complex.normSq (v r) := normSq_pos_of_deltaFlat hδlt hv r
  have hρne : ((Real.sqrt (Complex.normSq (v r)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sqrt6_pos.ne'
  dsimp [flatProj]
  push_cast
  field_simp [h6ne, hρne]

theorem dephasePhase_normSq {w : Coord → ℂ} (hw0 : Complex.normSq (w 0) = (1 : ℝ) / 6) :
    Complex.normSq (dephasePhase w) = 1 := by
  dsimp [dephasePhase]
  rw [map_mul, Complex.normSq_conj, hw0, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem dephasedFlatProj_zero {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) :
    dephasedFlatProj v 0 = (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) := by
  dsimp [dephasedFlatProj, dephasePhase]
  have hw0 : Complex.normSq (flatProj v 0) = (1 : ℝ) / 6 := flatProj_normSq hδlt hv 0
  have hmul : star (flatProj v 0) * flatProj v 0 = (((1 : ℝ) / 6 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hw0]
  have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt6_pos.ne'
  have h6sq : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = (6 : ℂ) := by
    exact_mod_cast sqrt6_sq
  calc
    star (flatProj v 0) * ((Real.sqrt 6 : ℝ) : ℂ) * flatProj v 0
        = (star (flatProj v 0) * flatProj v 0) * ((Real.sqrt 6 : ℝ) : ℂ) := by ring
    _ = (((1 : ℝ) / 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) := by rw [hmul]
    _ = (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) := by
          push_cast
          field_simp [h6ne]
          exact h6sq

theorem dephasedFlatProj_normSq {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (r : Coord) :
    Complex.normSq (dephasedFlatProj v r) = (1 : ℝ) / 6 := by
  dsimp [dephasedFlatProj]
  rw [map_mul, dephasePhase_normSq (flatProj_normSq hδlt hv 0), flatProj_normSq hδlt hv r, one_mul]

theorem vecInner_smul_right (c : ℂ) (u v : Coord → ℂ) :
    vecInner u (fun r => c * v r) = c * vecInner u v := by
  dsimp [vecInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem vecInner_smul_left (c : ℂ) (u v : Coord → ℂ) :
    vecInner (fun r => c * u r) v = star c * vecInner u v := by
  dsimp [vecInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul]
  ring

theorem normSq_vecInner_dephased_right {δ : ℝ} {u v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) :
    Complex.normSq (vecInner u (dephasedFlatProj v)) =
      Complex.normSq (vecInner u (flatProj v)) := by
  unfold dephasedFlatProj
  rw [vecInner_smul_right, map_mul, dephasePhase_normSq (flatProj_normSq hδlt hv 0), one_mul]

theorem normSq_vecInner_dephased_pair {δ : ℝ} {v v' : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v') :
    Complex.normSq (vecInner (dephasedFlatProj v) (dephasedFlatProj v')) =
      Complex.normSq (vecInner (flatProj v) (flatProj v')) := by
  unfold dephasedFlatProj
  rw [vecInner_smul_left, vecInner_smul_right, map_mul, map_mul,
    Complex.star_def, Complex.normSq_conj, dephasePhase_normSq (flatProj_normSq hδlt hv 0),
    dephasePhase_normSq (flatProj_normSq hδlt hv' 0), one_mul, one_mul]

theorem norm_vecInner_dephased_pair {δ : ℝ} {v v' : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v') :
    ‖vecInner (dephasedFlatProj v) (dephasedFlatProj v')‖ =
      ‖vecInner (flatProj v) (flatProj v')‖ := by
  have hsq : ‖vecInner (dephasedFlatProj v) (dephasedFlatProj v')‖ ^ 2 =
      ‖vecInner (flatProj v) (flatProj v')‖ ^ 2 := by
    simpa [Complex.sq_norm] using normSq_vecInner_dephased_pair hδlt hv hv'
  nlinarith [norm_nonneg (vecInner (dephasedFlatProj v) (dephasedFlatProj v')),
    norm_nonneg (vecInner (flatProj v) (flatProj v'))]

-- ============================================================================
-- Section 2: Sharp Radial-Phase Perturbation Bounds (Zero Square Roots)
-- ============================================================================

private lemma sqrt_six_rho_sub_one_abs_le {δ : ℝ} {v : Coord → ℂ}
    (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (r : Coord) :
    |Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1| ≤ 6 * δ := by
  have hpos : 0 < Complex.normSq (v r) := normSq_pos_of_deltaFlat hδlt hv r
  set a : ℝ := Real.sqrt 6 * Real.sqrt (Complex.normSq (v r))
  have ha0 : 0 ≤ a := mul_nonneg sqrt6_pos.le (Real.sqrt_nonneg _)
  have ha_sq : a ^ 2 = 6 * Complex.normSq (v r) := by
    dsimp [a]
    rw [mul_pow, sqrt6_sq, Real.sq_sqrt hpos.le]
  have hdiff : |a ^ 2 - 1| ≤ 6 * δ := by
    rw [ha_sq]
    have hmul : 6 * Complex.normSq (v r) - 1 = 6 * (Complex.normSq (v r) - (1 : ℝ) / 6) := by ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [hv r]
  have hfac : |a - 1| * (a + 1) = |a ^ 2 - 1| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < a + 1), ← abs_mul]
    congr 1; ring
  have h1 : |a - 1| * 1 ≤ |a - 1| * (a + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

private lemma sqrt_six_rho_sub_one_abs_le_sharp {δ : ℝ} {v : Coord → ℂ}
    (hδ8 : δ ≤ (1 : ℝ) / 8) (hv : IsDeltaFlat δ v) (r : Coord) :
    |Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1| ≤ 4 * δ := by
  have hδlt : δ < (1 : ℝ) / 6 := by linarith
  have hpos : 0 < Complex.normSq (v r) := normSq_pos_of_deltaFlat hδlt hv r
  set a : ℝ := Real.sqrt 6 * Real.sqrt (Complex.normSq (v r))
  have ha0 : 0 ≤ a := mul_nonneg sqrt6_pos.le (Real.sqrt_nonneg _)
  have ha_sq : a ^ 2 = 6 * Complex.normSq (v r) := by
    dsimp [a]
    rw [mul_pow, sqrt6_sq, Real.sq_sqrt hpos.le]
  have hr_lo : (1 : ℝ) / 6 - δ ≤ Complex.normSq (v r) := by linarith [(abs_le.mp (hv r)).1]
  have ha_ge : (1 : ℝ) / 2 ≤ a := by
    have hq : ((1 : ℝ) / 2) ^ 2 ≤ a ^ 2 := by rw [ha_sq]; linarith
    nlinarith
  have hdiff : |a ^ 2 - 1| ≤ 6 * δ := by
    rw [ha_sq]
    have hmul : 6 * Complex.normSq (v r) - 1 = 6 * (Complex.normSq (v r) - (1 : ℝ) / 6) := by ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [hv r]
  have hfac : |a - 1| * (a + 1) = |a ^ 2 - 1| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < a + 1), ← abs_mul]
    congr 1; ring
  have h32 : |a - 1| * ((3 : ℝ) / 2) ≤ |a - 1| * (a + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

/-- Universal `L²` radial perturbation bound: `∑ r, ‖v r - flatProj v r‖² ≤ (6 δ)²`. -/
theorem flatProj_l2_sq_le {δ : ℝ} {v : Coord → ℂ}
    (_hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) :
    ∑ r : Coord, Complex.normSq (v r - flatProj v r) ≤ (6 * δ) ^ 2 := by
  have hterm : ∀ r : Coord, Complex.normSq (v r - flatProj v r) ≤ (6 * δ) ^ 2 / 6 := by
    intro r
    have hsub : v r - flatProj v r =
        (((Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1 : ℝ) : ℂ)) * flatProj v r := by
      conv_lhs => rw [vec_eq_scale_flatProj hδlt hv r]
      push_cast; ring
    rw [hsub, map_mul, Complex.normSq_ofReal, flatProj_normSq hδlt hv r]
    have habs := sqrt_six_rho_sub_one_abs_le hδlt hv r
    have hsq : (Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1) ^ 2 ≤ (6 * δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith
  calc
    ∑ r : Coord, Complex.normSq (v r - flatProj v r)
        ≤ ∑ _r : Coord, ((6 * δ) ^ 2 / 6) := Finset.sum_le_sum fun r _ => hterm r
    _ = (6 * δ) ^ 2 := by simp; ring

/-- Sharpened `L²` radial perturbation bound for `δ ≤ 1/8`:
`∑ r, ‖v r - flatProj v r‖² ≤ (4 δ)²`. -/
theorem flatProj_l2_sq_le_sharp {δ : ℝ} {v : Coord → ℂ}
    (_hδ0 : 0 ≤ δ) (hδ8 : δ ≤ (1 : ℝ) / 8) (hv : IsDeltaFlat δ v) :
    ∑ r : Coord, Complex.normSq (v r - flatProj v r) ≤ (4 * δ) ^ 2 := by
  have hδlt : δ < (1 : ℝ) / 6 := by linarith
  have hterm : ∀ r : Coord, Complex.normSq (v r - flatProj v r) ≤ (4 * δ) ^ 2 / 6 := by
    intro r
    have hsub : v r - flatProj v r =
        (((Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1 : ℝ) : ℂ)) * flatProj v r := by
      conv_lhs => rw [vec_eq_scale_flatProj hδlt hv r]
      push_cast; ring
    rw [hsub, map_mul, Complex.normSq_ofReal, flatProj_normSq hδlt hv r]
    have habs := sqrt_six_rho_sub_one_abs_le_sharp hδ8 hv r
    have hsq : (Real.sqrt 6 * Real.sqrt (Complex.normSq (v r)) - 1) ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith
  calc
    ∑ r : Coord, Complex.normSq (v r - flatProj v r)
        ≤ ∑ _r : Coord, ((4 * δ) ^ 2 / 6) := Finset.sum_le_sum fun r _ => hterm r
    _ = (4 * δ) ^ 2 := by simp; ring

/-- Complex Cauchy-Schwarz on `ℂ⁶`: `‖⟨x, y⟩‖² ≤ (∑ ‖x r‖²) * (∑ ‖y r‖²)`. -/
theorem vecInner_normSq_le_prod (x y : Coord → ℂ) :
    Complex.normSq (vecInner x y) ≤
      (∑ r : Coord, Complex.normSq (x r)) * (∑ r : Coord, Complex.normSq (y r)) := by
  have hnorm : ‖vecInner x y‖ ≤ ∑ r : Coord, ‖x r‖ * ‖y r‖ := by
    calc
      ‖vecInner x y‖ = ‖∑ r : Coord, star (x r) * y r‖ := rfl
      _ ≤ ∑ r : Coord, ‖star (x r) * y r‖ := norm_sum_le _ _
      _ = ∑ r : Coord, ‖x r‖ * ‖y r‖ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [norm_mul, norm_star]
  have hcs : (∑ r : Coord, ‖x r‖ * ‖y r‖) ^ 2 ≤
      (∑ r : Coord, ‖x r‖ ^ 2) * (∑ r : Coord, ‖y r‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖x r‖) (fun r => ‖y r‖)
  have hsq : ‖vecInner x y‖ ^ 2 ≤ (∑ r : Coord, ‖x r‖ * ‖y r‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hle := le_trans hsq hcs
  simpa [Complex.sq_norm] using hle

theorem norm_vecInner_le_one {u v : Coord → ℂ} (hu : IsUnitVec u) (hv : IsUnitVec v) :
    ‖vecInner u v‖ ≤ 1 := by
  have hsq : ‖vecInner u v‖ ^ 2 ≤ 1 := by
    have h := vecInner_normSq_le_prod u v
    rw [hu, hv, mul_one, ← Complex.sq_norm] at h
    exact h
  nlinarith [norm_nonneg (vecInner u v)]

private lemma normSq_sub_abs_le_two_mul_norm {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |Complex.normSq a - Complex.normSq b| ≤ 2 * ‖a - b‖ := by
  rw [← Complex.sq_norm a, ← Complex.sq_norm b]
  have hfac : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
    congr 1; ring
  rw [hfac]
  have hrev : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have hsum : ‖a‖ + ‖b‖ ≤ 2 := by linarith
  calc
    |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) ≤ ‖a - b‖ * (‖a‖ + ‖b‖) :=
      mul_le_mul_of_nonneg_right hrev (add_nonneg (norm_nonneg a) (norm_nonneg b))
    _ ≤ ‖a - b‖ * 2 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 2 * ‖a - b‖ := mul_comm _ _

/-- **Exact weighted-sum pairwise inner-product perturbation (zero `δ²` term!)**:
for ANY two `δ`-nearly-flat vectors `v, v'` (`0 ≤ δ < 1/6`),
`‖⟨flatProj v, flatProj v'⟩ - ⟨v, v'⟩‖ ≤ 6 δ`. -/
theorem vecInner_flatProj_pair_sub_norm_le {δ : ℝ} {v v' : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v') :
    ‖vecInner (flatProj v) (flatProj v') - vecInner v v'‖ ≤ 6 * δ := by
  have hdiff : vecInner (flatProj v) (flatProj v') - vecInner v v' =
      ∑ r : Coord,
        (((1 - 6 * Real.sqrt (Complex.normSq (v r)) * Real.sqrt (Complex.normSq (v' r)) : ℝ) : ℂ)) *
          (star (flatProj v r) * flatProj v' r) := by
    dsimp [vecInner]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hvr := vec_eq_scale_flatProj hδlt hv r
    have hvr' := vec_eq_scale_flatProj hδlt hv' r
    conv_lhs => rw [hvr, hvr']
    rw [map_mul, Complex.conj_ofReal]
    have h6 : (((Real.sqrt 6 : ℝ) : ℂ)) * (((Real.sqrt 6 : ℝ) : ℂ)) = (6 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    push_cast
    linear_combination -h6 * (Real.sqrt (Complex.normSq (v r)) : ℂ) *
      (Real.sqrt (Complex.normSq (v' r)) : ℂ) * (starRingEnd ℂ) (flatProj v r) * flatProj v' r
  rw [hdiff]
  have hterm : ∀ r : Coord,
      ‖(((1 - 6 * Real.sqrt (Complex.normSq (v r)) * Real.sqrt (Complex.normSq (v' r)) : ℝ) : ℂ)) *
        (star (flatProj v r) * flatProj v' r)‖ ≤ δ := by
    intro r
    have hp1 : 0 < Complex.normSq (v r) := normSq_pos_of_deltaFlat hδlt hv r
    have hp2 : 0 < Complex.normSq (v' r) := normSq_pos_of_deltaFlat hδlt hv' r
    set ρ₁ : ℝ := Real.sqrt (Complex.normSq (v r))
    set ρ₂ : ℝ := Real.sqrt (Complex.normSq (v' r))
    have hρ₁ : 0 ≤ ρ₁ := Real.sqrt_nonneg _
    have hρ₂ : 0 ≤ ρ₂ := Real.sqrt_nonneg _
    have hlo1 : (1 : ℝ) / 6 - δ ≤ ρ₁ ^ 2 := by
      rw [Real.sq_sqrt hp1.le]; linarith [(abs_le.mp (hv r)).1]
    have hhi1 : ρ₁ ^ 2 ≤ (1 : ℝ) / 6 + δ := by
      rw [Real.sq_sqrt hp1.le]; linarith [(abs_le.mp (hv r)).2]
    have hlo2 : (1 : ℝ) / 6 - δ ≤ ρ₂ ^ 2 := by
      rw [Real.sq_sqrt hp2.le]; linarith [(abs_le.mp (hv' r)).1]
    have hhi2 : ρ₂ ^ 2 ≤ (1 : ℝ) / 6 + δ := by
      rw [Real.sq_sqrt hp2.le]; linarith [(abs_le.mp (hv' r)).2]
    have hprod_lo : (1 : ℝ) / 6 - δ ≤ ρ₁ * ρ₂ := by
      have hsq_lo : ((1 : ℝ) / 6 - δ) ^ 2 ≤ (ρ₁ * ρ₂) ^ 2 := by
        rw [mul_pow, sq]
        exact mul_le_mul hlo1 hlo2 (by linarith) (by positivity)
      nlinarith [mul_nonneg hρ₁ hρ₂]
    have hprod_hi : ρ₁ * ρ₂ ≤ (1 : ℝ) / 6 + δ := by
      have hsq_hi : (ρ₁ * ρ₂) ^ 2 ≤ ((1 : ℝ) / 6 + δ) ^ 2 := by
        rw [mul_pow, sq ((1 : ℝ) / 6 + δ)]
        exact mul_le_mul hhi1 hhi2 (sq_nonneg _) (by linarith)
      nlinarith [mul_nonneg hρ₁ hρ₂]
    have hweight : |1 - 6 * ρ₁ * ρ₂| ≤ 6 * δ := by
      rw [abs_le]; constructor <;> linarith
    have hw_norm : ‖star (flatProj v r) * flatProj v' r‖ = (1 : ℝ) / 6 := by
      have hnsq : ‖star (flatProj v r) * flatProj v' r‖ ^ 2 = ((1 : ℝ) / 6) ^ 2 := by
        rw [Complex.sq_norm, map_mul, Complex.star_def, Complex.normSq_conj,
          flatProj_normSq hδlt hv r, flatProj_normSq hδlt hv' r]
        ring
      nlinarith [norm_nonneg (star (flatProj v r) * flatProj v' r)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm]
    linarith
  calc
    ‖∑ r : Coord,
        (((1 - 6 * Real.sqrt (Complex.normSq (v r)) * Real.sqrt (Complex.normSq (v' r)) : ℝ) : ℂ)) *
          (star (flatProj v r) * flatProj v' r)‖
        ≤ ∑ r : Coord,
            ‖(((1 - 6 * Real.sqrt (Complex.normSq (v r)) * Real.sqrt (Complex.normSq (v' r)) : ℝ) : ℂ)) *
              (star (flatProj v r) * flatProj v' r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Coord, δ := Finset.sum_le_sum fun r _ => hterm r
    _ = 6 * δ := by simp

/-- Sharp orthogonality transfer: if `⟨v, v'⟩ = 0` for `δ`-nearly-flat `v, v'`, then
`‖⟨flatProj v, flatProj v'⟩‖ ≤ 6 δ` (zero `δ²` error term). -/
theorem vecInner_flatProj_ortho_norm_le {δ : ℝ} {v v' : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v')
    (horth : vecInner v v' = 0) :
    ‖vecInner (flatProj v) (flatProj v')‖ ≤ 6 * δ := by
  have h := vecInner_flatProj_pair_sub_norm_le hδ0 hδlt hv hv'
  rwa [horth, sub_zero] at h

/-- Squared orthogonality transfer: `⟨v, v'⟩ = 0` forces `|⟨flatProj v, flatProj v'⟩|² ≤ 36 δ²`. -/
theorem normSq_vecInner_flatProj_ortho_le {δ : ℝ} {v v' : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6) (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v')
    (horth : vecInner v v' = 0) :
    Complex.normSq (vecInner (flatProj v) (flatProj v')) ≤ 36 * δ ^ 2 := by
  have h := vecInner_flatProj_ortho_norm_le hδ0 hδlt hv hv' horth
  rw [← Complex.sq_norm]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

/-- Pairwise overlap perturbation between two `δ`-nearly-flat unit vectors:
`||⟨flatProj v, flatProj v'⟩|² - |⟨v, v'⟩|²| ≤ 12 δ` for all `0 ≤ δ < 1/6`. -/
theorem normSq_vecInner_flatProj_pair_diff {δ : ℝ} {v v' : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6)
    (huv : IsUnitVec v) (huv' : IsUnitVec v')
    (hv : IsDeltaFlat δ v) (hv' : IsDeltaFlat δ v') :
    |Complex.normSq (vecInner (flatProj v) (flatProj v')) - Complex.normSq (vecInner v v')| ≤
      12 * δ := by
  have ha := norm_vecInner_le_one (flatProj_isUnit hδlt hv) (flatProj_isUnit hδlt hv')
  have hb := norm_vecInner_le_one huv huv'
  have h2 := normSq_sub_abs_le_two_mul_norm ha hb
  have hd := vecInner_flatProj_pair_sub_norm_le hδ0 hδlt hv hv'
  linarith

/-- Overlap perturbation against ANY unit vector `u` (no flatness assumed on `u`):
`||⟨u, flatProj v⟩|² - |⟨u, v⟩|²| ≤ 12 δ` for all `0 ≤ δ < 1/6`. -/
theorem normSq_vecInner_unit_flatProj_diff {δ : ℝ} {u v : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < (1 : ℝ) / 6)
    (hu : IsUnitVec u) (huv : IsUnitVec v) (hv : IsDeltaFlat δ v) :
    |Complex.normSq (vecInner u (flatProj v)) - Complex.normSq (vecInner u v)| ≤ 12 * δ := by
  have ha := norm_vecInner_le_one hu (flatProj_isUnit hδlt hv)
  have hb := norm_vecInner_le_one hu huv
  have h2 := normSq_sub_abs_le_two_mul_norm ha hb
  have hsub : vecInner u (flatProj v) - vecInner u v = vecInner u (fun r => flatProj v r - v r) := by
    dsimp [vecInner]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hl2 : ∑ r : Coord, Complex.normSq (flatProj v r - v r) ≤ (6 * δ) ^ 2 := by
    have heq : (∑ r : Coord, Complex.normSq (flatProj v r - v r)) =
        ∑ r : Coord, Complex.normSq (v r - flatProj v r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show flatProj v r - v r = -(v r - flatProj v r) by ring, Complex.normSq_neg]
    rw [heq]
    exact flatProj_l2_sq_le hδ0 hδlt hv
  have hcs := vecInner_normSq_le_prod u (fun r => flatProj v r - v r)
  rw [hu, one_mul, ← Complex.sq_norm] at hcs
  have hnorm : ‖vecInner u (flatProj v) - vecInner u v‖ ≤ 6 * δ := by
    rw [hsub]
    nlinarith [norm_nonneg (vecInner u (fun r => flatProj v r - v r))]
  linarith

/-- Sharpened overlap perturbation against ANY unit vector `u` when `0 ≤ δ ≤ 1/8`:
`||⟨u, flatProj v⟩|² - |⟨u, v⟩|²| ≤ 8 δ`. -/
theorem normSq_vecInner_unit_flatProj_diff_sharp {δ : ℝ} {u v : Coord → ℂ}
    (hδ0 : 0 ≤ δ) (hδ8 : δ ≤ (1 : ℝ) / 8)
    (hu : IsUnitVec u) (huv : IsUnitVec v) (hv : IsDeltaFlat δ v) :
    |Complex.normSq (vecInner u (flatProj v)) - Complex.normSq (vecInner u v)| ≤ 8 * δ := by
  have hδlt : δ < (1 : ℝ) / 6 := by linarith
  have ha := norm_vecInner_le_one hu (flatProj_isUnit hδlt hv)
  have hb := norm_vecInner_le_one hu huv
  have h2 := normSq_sub_abs_le_two_mul_norm ha hb
  have hsub : vecInner u (flatProj v) - vecInner u v = vecInner u (fun r => flatProj v r - v r) := by
    dsimp [vecInner]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hl2 : ∑ r : Coord, Complex.normSq (flatProj v r - v r) ≤ (4 * δ) ^ 2 := by
    have heq : (∑ r : Coord, Complex.normSq (flatProj v r - v r)) =
        ∑ r : Coord, Complex.normSq (v r - flatProj v r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show flatProj v r - v r = -(v r - flatProj v r) by ring, Complex.normSq_neg]
    rw [heq]
    exact flatProj_l2_sq_le_sharp hδ0 hδ8 hv
  have hcs := vecInner_normSq_le_prod u (fun r => flatProj v r - v r)
  rw [hu, one_mul, ← Complex.sq_norm] at hcs
  have hnorm : ‖vecInner u (flatProj v) - vecInner u v‖ ≤ 4 * δ := by
    rw [hsub]
    nlinarith [norm_nonneg (vecInner u (fun r => flatProj v r - v r))]
  linarith

-- ============================================================================
-- Section 3: Exact-Margin Certificate -> QuantitativeLandingTerms.local_exclusion
-- ============================================================================

/-- Exact-margin flat-ray cover and bipartite 6-clique exclusion certificate over a
two-basis region `Region : CMatrix → CMatrix → Prop`. -/
structure DeltaBandCoverCert (Region : CMatrix → CMatrix → Prop) (γH γOrth γCross : ℚ) where
  Label : Type
  ortho : Label → Label → Prop
  compat : Label → Label → Prop
  covers : Label → (Coord → ℂ) → Prop
  hRegionCover :
    ∀ B₀ B₁ : CMatrix,
      B₀.conjTranspose * B₀ = 1 → B₁.conjTranspose * B₁ = 1 → Region B₀ B₁ →
      ∀ w : Coord → ℂ,
        w 0 = (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) →
        (∀ r : Coord, Complex.normSq (w r) = (1 : ℝ) / 6) →
        (∃ a : Label, covers a w) ∨
        (∃ c : Coord, |Complex.normSq (vecInner (fun r => (B₀.conjTranspose * B₁) r c) w) - (1 : ℝ) / 6| > (γH : ℝ))
  hOrthoSound :
    ∀ a b : Label, ∀ w w' : Coord → ℂ,
      covers a w → covers b w' → ¬ ortho a b → ‖vecInner w w'‖ > (γOrth : ℝ)
  hCompatSound :
    ∀ a b : Label, ∀ w w' : Coord → ℂ,
      covers a w → covers b w' → ¬ compat a b →
      |Complex.normSq (vecInner w w') - (1 : ℝ) / 6| > (γCross : ℝ)
  hNoBipartite6Clique :
    ∀ a b : Fin 6 → Label,
      (∀ i j : Fin 6, i ≠ j → ortho (a i) (a j)) →
      (∀ i j : Fin 6, i ≠ j → ortho (b i) (b j)) →
      ¬ (∀ i j : Fin 6, compat (a i) (b j))

private lemma exists_compl_pair_fin4 {r s : Fin 4} (hrs : r < s) :
    ∃ p q : Fin 4, p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ p ≠ q := by
  fin_cases r <;> fin_cases s <;> try (exfalso; revert hrs; decide)
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

private lemma band_symm {B' : Fin 4 → CMatrix} {δ : ℝ}
    (hBand : ∀ r s : Fin 4, r < s → ∀ i j : Coord,
      |Complex.normSq (((B' r).conjTranspose * B' s) i j) - (1 : ℝ) / 6| ≤ δ)
    {a b : Fin 4} (hab : a ≠ b) (i j : Coord) :
    |Complex.normSq (((B' a).conjTranspose * B' b) i j) - (1 : ℝ) / 6| ≤ δ := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hBand a b hlt i j
  · have htr : ((B' a).conjTranspose * B' b) i j =
        star (((B' b).conjTranspose * B' a) j i) := by
      have h := congrArg (fun M : CMatrix => M i j)
        (Matrix.conjTranspose_mul (B' b).conjTranspose (B' a))
      simpa [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [htr, Complex.star_def, Complex.normSq_conj]
    exact hBand b a hgt j i

private lemma unitary_mul_unitary {U V : CMatrix}
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1) :
    (U * V).conjTranspose * (U * V) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U V,
    hU, Matrix.one_mul, hV]

private lemma unitary_col_inner {M : CMatrix} (hM : M.conjTranspose * M = 1) (i j : Coord) :
    vecInner (fun k => M k i) (fun k => M k j) = if i = j then 1 else 0 := by
  have h := congrArg (fun N : CMatrix => N i j) hM
  simpa [vecInner, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

private lemma unitary_col_isUnit {M : CMatrix} (hM : M.conjTranspose * M = 1) (j : Coord) :
    IsUnitVec (fun k => M k j) := by
  have h := unitary_col_inner hM j j
  simp only [↓reduceIte] at h
  dsimp [IsUnitVec]
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ r : Coord, (Complex.normSq (M r j) : ℂ)
        = ∑ r : Coord, star (M r j) * M r j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
    _ = 1 := h

private lemma vecInner_left_unitary_mul {B₀ A C : CMatrix}
    (hB₀ : B₀.conjTranspose * B₀ = 1) (i j : Coord) :
    vecInner (fun k => (B₀.conjTranspose * A) k i) (fun k => (B₀.conjTranspose * C) k j) =
      (A.conjTranspose * C) i j := by
  have hcomm : B₀ * B₀.conjTranspose = 1 := mul_eq_one_comm.mp hB₀
  have hprod : (B₀.conjTranspose * A).conjTranspose * (B₀.conjTranspose * C) =
      A.conjTranspose * C := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc B₀ B₀.conjTranspose C, hcomm, Matrix.one_mul]
  have h := congrArg (fun N : CMatrix => N i j) hprod
  simpa [vecInner, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h

set_option linter.constructorNameAsVariable false in
/-- **Main `δ`-band local exclusion theorem** (matches `QuantitativeLandingTerms.local_exclusion`
exactly for all `r < s : Fin 4`):
any exact-margin `DeltaBandCoverCert` with `13 δ ≤ γH`, `6 δ ≤ γOrth`, `13 δ ≤ γCross`
(and `0 < δ < 1/6`) excludes every unitary quadruple landing a pair into `Region`
with all 216 cross-overlaps in the closed `δ`-band. -/
theorem local_exclusion_of_deltaBandCoverCert
    {Region : CMatrix → CMatrix → Prop} {γH γOrth γCross δ : ℚ}
    (cert : DeltaBandCoverCert Region γH γOrth γCross)
    (hδPos : 0 < δ) (hδLt : δ < 1 / 6)
    (hH : 13 * δ ≤ γH) (hOrth : 6 * δ ≤ γOrth) (hCross : 13 * δ ≤ γCross) :
    ∀ B' : Fin 4 → CMatrix,
      (∀ a : Fin 4, (B' a).conjTranspose * B' a = 1) →
      (∃ r s : Fin 4, r < s ∧ Region (B' r) (B' s)) →
      (∀ r s : Fin 4, r < s → ∀ i j : Coord,
        |Complex.normSq (((B' r).conjTranspose * B' s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ)) →
      False := by
  intro B' hU ⟨r, s, hrs, hReg⟩ hBand
  have hδ0R : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδPos.le
  have hδLtR : (δ : ℝ) < (1 : ℝ) / 6 := by
    simpa using (Rat.cast_lt (K := ℝ).mpr hδLt)
  have hHR : 13 * (δ : ℝ) ≤ (γH : ℝ) := by exact_mod_cast hH
  have hOrthR : 6 * (δ : ℝ) ≤ (γOrth : ℝ) := by exact_mod_cast hOrth
  have hCrossR : 13 * (δ : ℝ) ≤ (γCross : ℝ) := by exact_mod_cast hCross
  obtain ⟨p, q, hpr, hps, hqr, hqs, hpq⟩ := exists_compl_pair_fin4 hrs
  have hB₀_adj : (B' r).conjTranspose.conjTranspose * (B' r).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (hU r)
  let M₁ : CMatrix := (B' r).conjTranspose * B' s
  let Mp : CMatrix := (B' r).conjTranspose * B' p
  let Mq : CMatrix := (B' r).conjTranspose * B' q
  have hM₁ : M₁.conjTranspose * M₁ = 1 := unitary_mul_unitary hB₀_adj (hU s)
  have hMp : Mp.conjTranspose * Mp = 1 := unitary_mul_unitary hB₀_adj (hU p)
  have hMq : Mq.conjTranspose * Mq = 1 := unitary_mul_unitary hB₀_adj (hU q)
  have hFlatP : ∀ i : Coord, IsDeltaFlat (δ : ℝ) (fun k => Mp k i) := fun i k =>
    band_symm hBand hpr.symm k i
  have hFlatQ : ∀ j : Coord, IsDeltaFlat (δ : ℝ) (fun k => Mq k j) := fun j k =>
    band_symm hBand hqr.symm k j
  have hAssign : ∀ (M : CMatrix) (t : Fin 4), t ≠ r → t ≠ s →
      M = (B' r).conjTranspose * B' t →
      M.conjTranspose * M = 1 →
      (∀ i : Coord, IsDeltaFlat (δ : ℝ) (fun k => M k i)) →
      ∀ i : Coord, ∃ a : cert.Label, cert.covers a (dephasedFlatProj (fun k => M k i)) := by
    intro M t htr hts hMeq hMU hFlatM i
    have hcov := cert.hRegionCover (B' r) (B' s) (hU r) (hU s) hReg
      (dephasedFlatProj (fun k => M k i))
      (dephasedFlatProj_zero hδLtR (hFlatM i))
      (dephasedFlatProj_normSq hδLtR (hFlatM i))
    rcases hcov with hlbl | ⟨c, hgap⟩
    · exact hlbl
    · exfalso
      have hdiff := normSq_vecInner_unit_flatProj_diff hδ0R hδLtR
        (unitary_col_isUnit hM₁ c) (unitary_col_isUnit hMU i) (hFlatM i)
      rw [← normSq_vecInner_dephased_right hδLtR (hFlatM i)] at hdiff
      have hinner_eq : vecInner (fun k => M₁ k c) (fun k => M k i) =
          ((B' s).conjTranspose * B' t) c i := by
        rw [hMeq]
        exact vecInner_left_unitary_mul (hU r) c i
      have hband_st : |Complex.normSq (vecInner (fun k => M₁ k c) (fun k => M k i)) - (1 : ℝ) / 6| ≤
          (δ : ℝ) := by
        rw [hinner_eq]
        exact band_symm hBand hts.symm c i
      have htri : |Complex.normSq (vecInner (fun k => M₁ k c) (dephasedFlatProj (fun k => M k i))) -
          (1 : ℝ) / 6| ≤ 13 * (δ : ℝ) := by
        have h1 := abs_add_le
          (Complex.normSq (vecInner (fun k => M₁ k c) (dephasedFlatProj (fun k => M k i))) -
            Complex.normSq (vecInner (fun k => M₁ k c) (fun k => M k i)))
          (Complex.normSq (vecInner (fun k => M₁ k c) (fun k => M k i)) - (1 : ℝ) / 6)
        have hsum :
            (Complex.normSq (vecInner (fun k => M₁ k c) (dephasedFlatProj (fun k => M k i))) -
              Complex.normSq (vecInner (fun k => M₁ k c) (fun k => M k i))) +
            (Complex.normSq (vecInner (fun k => M₁ k c) (fun k => M k i)) - (1 : ℝ) / 6) =
            Complex.normSq (vecInner (fun k => M₁ k c) (dephasedFlatProj (fun k => M k i))) -
              (1 : ℝ) / 6 := by ring
        rw [hsum] at h1
        linarith
      linarith
  choose a ha using hAssign Mp p hpr hps rfl hMp hFlatP
  choose b hb using hAssign Mq q hqr hqs rfl hMq hFlatQ
  have hOrthoP : ∀ i j : Fin 6, i ≠ j → cert.ortho (a i) (a j) := by
    intro i j hij
    by_contra hnot
    have hgt := cert.hOrthoSound (a i) (a j) _ _ (ha i) (ha j) hnot
    rw [norm_vecInner_dephased_pair hδLtR (hFlatP i) (hFlatP j)] at hgt
    have horth : vecInner (fun k => Mp k i) (fun k => Mp k j) = 0 := by
      rw [unitary_col_inner hMp i j, ite_eq_right hij]
    have hle := vecInner_flatProj_ortho_norm_le hδ0R hδLtR (hFlatP i) (hFlatP j) horth
    linarith
  have hOrthoQ : ∀ i j : Fin 6, i ≠ j → cert.ortho (b i) (b j) := by
    intro i j hij
    by_contra hnot
    have hgt := cert.hOrthoSound (b i) (b j) _ _ (hb i) (hb j) hnot
    rw [norm_vecInner_dephased_pair hδLtR (hFlatQ i) (hFlatQ j)] at hgt
    have horth : vecInner (fun k => Mq k i) (fun k => Mq k j) = 0 := by
      rw [unitary_col_inner hMq i j, ite_eq_right hij]
    have hle := vecInner_flatProj_ortho_norm_le hδ0R hδLtR (hFlatQ i) (hFlatQ j) horth
    linarith
  -- Delegate cross-basis gap extraction to `ForcedRay.crossGapOfCliques`
  have hGap := MUB.ForcedRay.crossGapOfCliques
    cert.ortho cert.compat cert.covers
    (fun w w' => |Complex.normSq (vecInner w w') - (1 : ℝ) / 6| > (γCross : ℝ))
    cert.hCompatSound cert.hNoBipartite6Clique
    (fun i => dephasedFlatProj (fun k => Mp k i))
    (fun j => dephasedFlatProj (fun k => Mq k j))
    a b ha hb hOrthoP hOrthoQ
  obtain ⟨i, j, hgapCross⟩ := hGap
  rw [normSq_vecInner_dephased_pair hδLtR (hFlatP i) (hFlatQ j)] at hgapCross
  have hpair := normSq_vecInner_flatProj_pair_diff hδ0R hδLtR
    (unitary_col_isUnit hMp i) (unitary_col_isUnit hMq j) (hFlatP i) (hFlatQ j)
  have hband_pq : |Complex.normSq (vecInner (fun k => Mp k i) (fun k => Mq k j)) - (1 : ℝ) / 6| ≤
      (δ : ℝ) := by
    rw [vecInner_left_unitary_mul (hU r) i j]
    exact band_symm hBand hpq i j
  have htri : |Complex.normSq (vecInner (flatProj (fun k => Mp k i)) (flatProj (fun k => Mq k j))) -
      (1 : ℝ) / 6| ≤ 13 * (δ : ℝ) := by
    have h1 := abs_add_le
      (Complex.normSq (vecInner (flatProj (fun k => Mp k i)) (flatProj (fun k => Mq k j))) -
        Complex.normSq (vecInner (fun k => Mp k i) (fun k => Mq k j)))
      (Complex.normSq (vecInner (fun k => Mp k i) (fun k => Mq k j)) - (1 : ℝ) / 6)
    have hsum :
        (Complex.normSq (vecInner (flatProj (fun k => Mp k i)) (flatProj (fun k => Mq k j))) -
          Complex.normSq (vecInner (fun k => Mp k i) (fun k => Mq k j))) +
        (Complex.normSq (vecInner (fun k => Mp k i) (fun k => Mq k j)) - (1 : ℝ) / 6) =
        Complex.normSq (vecInner (flatProj (fun k => Mp k i)) (flatProj (fun k => Mq k j))) -
          (1 : ℝ) / 6 := by ring
    rw [hsum] at h1
    linarith
  linarith

/-- Indexed original-order discrepancy witness: any unitary quadruple landing a pair
into `Region` admits original indices `r < s`, `i, j : Fin 6` violating `δ`. -/
theorem indexed_witness_of_deltaBandCoverCert
    {Region : CMatrix → CMatrix → Prop} {γH γOrth γCross δ : ℚ}
    (cert : DeltaBandCoverCert Region γH γOrth γCross)
    (hδPos : 0 < δ) (hδLt : δ < 1 / 6)
    (hH : 13 * δ ≤ γH) (hOrth : 6 * δ ≤ γOrth) (hCross : 13 * δ ≤ γCross)
    (B' : Fin 4 → CMatrix) (hU : ∀ a : Fin 4, (B' a).conjTranspose * B' a = 1)
    (hReg : ∃ r s : Fin 4, r < s ∧ Region (B' r) (B' s)) :
    ∃ r s : Fin 4, r < s ∧ ∃ i j : Coord,
      |Complex.normSq (((B' r).conjTranspose * B' s) i j) - (1 : ℝ) / 6| > (δ : ℝ) := by
  by_contra hNo
  push Not at hNo
  exact local_exclusion_of_deltaBandCoverCert cert hδPos hδLt hH hOrth hCross B' hU hReg hNo

/-- Composes a `δ`-band landing proof with a `DeltaBandCoverCert` into `GlobalGapWitness δ`. -/
theorem globalGapWitness_of_deltaBandLanding
    {Region : CMatrix → CMatrix → Prop} {γH γOrth γCross δ : ℚ}
    (cert : DeltaBandCoverCert Region γH γOrth γCross)
    (hδPos : 0 < δ) (hδLt : δ < 1 / 6)
    (hH : 13 * δ ≤ γH) (hOrth : 6 * δ ≤ γOrth) (hCross : 13 * δ ≤ γCross)
    (hLand :
      ∀ B : Fin 4 → CMatrix,
        (∀ a : Fin 4, (B a).conjTranspose * B a = 1) →
        (∀ r s : Fin 4, r < s → ∀ i j : Coord,
          |Complex.normSq (((B r).conjTranspose * B s) i j) - (1 : ℝ) / 6| ≤ (δ : ℝ)) →
        ∃ (U : CMatrix) (r s : Fin 4),
          U.conjTranspose * U = 1 ∧ r < s ∧ Region (U * B r) (U * B s)) :
    GlobalGapWitness δ :=
  globalGapWitness_of_quantitativeLanding {
    hPos := hδPos
    Region := Region
    landing := hLand
    local_exclusion :=
      local_exclusion_of_deltaBandCoverCert cert hδPos hδLt hH hOrth hCross
  }

-- ============================================================================
-- Section 4: Integer `Span` Margin Bridge & Concrete `ReflectedSlices` Upgrade
-- ============================================================================

/-- Converts an integer `Span.misses` strip `[6 S⁴ - M, 6 S⁴ + M]` on `colDotRect.normSq`
into an exact rational overlap margin `> M / (36 S⁴)` against `scale H`. -/
theorem normSq_margin_of_span_misses {S : ℕ+} {s : Span} {M : ℤ} {x : ℝ}
    (hm : s.misses (6 * (S : ℤ) ^ 4 - M) (6 * (S : ℤ) ^ 4 + M) = true)
    (hx : s.has ((S * S) * (S * S)) x) :
    |x / 36 - (1 : ℝ) / 6| > (M : ℝ) / (36 * (S : ℝ) ^ 4) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S.pos
  have hS4pos : (0 : ℝ) < (S : ℝ) ^ 4 := pow_pos hSpos 4
  have hmiss := Span.misses_sound hm hx
  have hcastS : (((S * S) * (S * S) : ℕ+) : ℝ) = (S : ℝ) ^ 4 := by
    push_cast; ring
  rw [hcastS] at hmiss
  by_contra hle
  push Not at hle
  have habs := abs_le.mp hle
  have h1 : (6 * (S : ℝ) ^ 4 - (M : ℝ)) ≤ (S : ℝ) ^ 4 * x := by
    have hlo : -((M : ℝ) / (36 * (S : ℝ) ^ 4)) ≤ x / 36 - (1 : ℝ) / 6 := habs.1
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 36 * (S : ℝ) ^ 4)
    have hL : 36 * (S : ℝ) ^ 4 * (-((M : ℝ) / (36 * (S : ℝ) ^ 4))) = -(M : ℝ) := by
      field_simp [hS4pos.ne']
    have hR : 36 * (S : ℝ) ^ 4 * (x / 36 - (1 : ℝ) / 6) =
        (S : ℝ) ^ 4 * x - 6 * (S : ℝ) ^ 4 := by ring
    linarith
  have h2 : (S : ℝ) ^ 4 * x ≤ (6 * (S : ℝ) ^ 4 + (M : ℝ)) := by
    have hhi : x / 36 - (1 : ℝ) / 6 ≤ (M : ℝ) / (36 * (S : ℝ) ^ 4) := habs.2
    have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 36 * (S : ℝ) ^ 4)
    have hR : 36 * (S : ℝ) ^ 4 * ((M : ℝ) / (36 * (S : ℝ) ^ 4)) = (M : ℝ) := by
      field_simp [hS4pos.ne']
    have hL : 36 * (S : ℝ) ^ 4 * (x / 36 - (1 : ℝ) / 6) =
        (S : ℝ) ^ 4 * x - 6 * (S : ℝ) ^ 4 := by ring
    linarith
  apply hmiss
  constructor <;> push_cast <;> linarith

/-- Explicit integer margin `M = 4 * sliceS^4` (`γ_H = 4/36 = 1/9`) for the reflected tile
corner box `[0, 1/64]^5` against column `1` of `sliceHconj`. -/
def cornerBoxMargin : ℤ := 4 * (sliceS : ℤ) ^ 4

def checkCornerBoxMargin : Bool :=
  rectEnclosesBox sliceS cornerArcRect (exp2PiIBox cornerPhaseInterval) &&
  (colDotRect sliceHconj 1 cornerVRect).normSq.misses
    (6 * (sliceS : ℤ) ^ 4 - cornerBoxMargin)
    (6 * (sliceS : ℤ) ^ 4 + cornerBoxMargin)

theorem cornerBoxMargin_ok : checkCornerBoxMargin = true := by
  decide +kernel

private lemma colDotRect_has_local {S : ℕ+} {Hconj : Fin 6 → Coord → Rect} {H : CMatrix}
    (hH : HconjCorrect S Hconj H) (c : Coord) {vRect : Fin 6 → Rect} {v : Coord → ℂ}
    (hv : ∀ r : Coord, (vRect r).has S (v r)) :
    (colDotRect Hconj c vRect).has (S * S) (∑ r : Coord, star (H r c) * v r) := by
  have ht (r : Coord) : ((Hconj c r).times (vRect r)).has (S * S) (star (H r c) * v r) :=
    Rect.times_has (hH c r) (hv r)
  have hsum : (∑ r : Coord, star (H r c) * v r) =
      ((((star (H 0 c) * v 0 + star (H 1 c) * v 1) + star (H 2 c) * v 2) +
        star (H 3 c) * v 3) + star (H 4 c) * v 4) + star (H 5 c) * v 5 := by
    rw [Fin.sum_univ_six]
  rw [hsum]
  exact Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has (Rect.plus_has
    (ht 0) (ht 1)) (ht 2)) (ht 3)) (ht 4)) (ht 5)

/-- **Concrete kernel-verified `δ`-band corner-box exclusion on `ReflectedSlices`**:
for every `(a, b) ∈ sliceABox × sliceBBox`, every unitary `scale H` in the `±3/2000` collar,
and every `δ`-nearly-flat unit vector `v` (`0 ≤ δ ≤ 1 / 144`) whose dephased flat projection
has phase coordinates in `[0, 1/64]^5`, the overlap against column `1` of `scale H`
strictly violates the `δ`-band: `| |⟨(scale H)_1, v⟩|² - 1/6 | > δ`. -/
theorem slice_collar_excludes_corner_box_delta
    {a b : ℝ} (ha : sliceABox.mem a) (hb : sliceBBox.mem b)
    {H : CMatrix}
    (hHunit : (scale H).conjTranspose * scale H = 1)
    (hpert : ∀ r c : Coord,
      |(H r c - fourierDitaMatrix a b r c).re| ≤ (sliceEps : ℝ) ∧
      |(H r c - fourierDitaMatrix a b r c).im| ≤ (sliceEps : ℝ))
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hδle : δ ≤ 1 / 144)
    {v : Coord → ℂ} (huv : IsUnitVec v) (hvFlat : IsDeltaFlat (δ : ℝ) v)
    {φ : Fin 5 → ℝ} (hφ : ∀ k : Fin 5, cornerPhaseInterval.mem (φ k))
    (hproj : dephasedFlatProj v = fun r : Coord =>
      (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) *
        (if hr : r = 0 then (1 : ℂ)
         else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I))) :
    |Complex.normSq (vecInner (fun r => (scale H) r 1) v) - (1 : ℝ) / 6| > (δ : ℝ) := by
  have hc := cornerBoxMargin_ok
  simp only [checkCornerBoxMargin, Bool.and_eq_true] at hc
  have hH := sliceHconj_correct ha hb hpert
  let z : Coord → ℂ := fun r =>
    if hr : r = 0 then (1 : ℂ)
    else Complex.exp (2 * Real.pi * φ ⟨r.val - 1, by omega⟩ * Complex.I)
  have hz : ∀ r : Coord, (cornerVRect r).has sliceS (z r) := by
    intro r
    cases r using Fin.cases with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [z, cornerVRect]
    | succ k =>
      have hne : k.succ ≠ (0 : Coord) := Fin.succ_ne_zero k
      simp only [z, hne, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel, cornerVRect]
      exact rectEnclosesBox_sound hc.1 (exp2PiIBox_mem cornerPhaseInterval (hφ k))
  have hnsq := Rect.normSq_has (colDotRect_has_local hH 1 hz)
  have hmargin := normSq_margin_of_span_misses hc.2 hnsq
  have hγ : ((cornerBoxMargin : ℝ) / (36 * (sliceS : ℝ) ^ 4)) = (1 : ℝ) / 9 := by
    dsimp [cornerBoxMargin]
    have hSpos : (0 : ℝ) < (sliceS : ℝ) ^ 4 := pow_pos (by exact_mod_cast sliceS.pos) 4
    push_cast
    field_simp [hSpos.ne']
    norm_num
  rw [hγ] at hmargin
  have hinner_scale : Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) =
      Complex.normSq (∑ r : Coord, star (H r 1) * z r) / 36 := by
    have hvec : vecInner (fun r => (scale H) r 1) (dephasedFlatProj v) =
        (((6 : ℝ) : ℂ)⁻¹) * ∑ r : Coord, star (H r 1) * z r := by
      dsimp [vecInner, scale]
      rw [hproj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h6sq : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = (6 : ℂ) := by
        exact_mod_cast sqrt6_sq
      have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt6_pos.ne'
      have hinv : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (((6 : ℝ) : ℂ)⁻¹) := by
        push_cast
        field_simp [h6ne]
        exact h6sq.symm
      change (starRingEnd ℂ) ((((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * H r 1) *
          ((((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * z r) =
        (((6 : ℝ) : ℂ)⁻¹) * ((starRingEnd ℂ) (H r 1) * z r)
      rw [map_mul, Complex.conj_inv, Complex.conj_ofReal]
      calc
        (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (starRingEnd ℂ) (H r 1) *
            ((((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * z r)
            = ((((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹)) *
                ((starRingEnd ℂ) (H r 1) * z r) := by ring
        _ = (((6 : ℝ) : ℂ)⁻¹) * ((starRingEnd ℂ) (H r 1) * z r) := by rw [hinv]
    rw [hvec, map_mul, map_inv₀, Complex.normSq_ofReal]
    ring
  rw [← hinner_scale] at hmargin
  have hδ0R : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hδ8R : (δ : ℝ) ≤ (1 : ℝ) / 8 := by
    have h : δ ≤ 1 / 8 := le_trans hδle (by norm_num)
    simpa using (Rat.cast_le (K := ℝ).mpr h)
  have hδltR : (δ : ℝ) < (1 : ℝ) / 6 := by linarith
  have hdiff := normSq_vecInner_unit_flatProj_diff_sharp hδ0R hδ8R
    (unitary_col_isUnit hHunit 1) huv hvFlat
  rw [← normSq_vecInner_dephased_right hδltR hvFlat] at hdiff
  have htri : |Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) - (1 : ℝ) / 6| ≤
      |Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) -
        Complex.normSq (vecInner (fun r => (scale H) r 1) v)| +
      |Complex.normSq (vecInner (fun r => (scale H) r 1) v) - (1 : ℝ) / 6| := by
    have h1 := abs_add_le
      (Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) -
        Complex.normSq (vecInner (fun r => (scale H) r 1) v))
      (Complex.normSq (vecInner (fun r => (scale H) r 1) v) - (1 : ℝ) / 6)
    have hsum :
        (Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) -
          Complex.normSq (vecInner (fun r => (scale H) r 1) v)) +
        (Complex.normSq (vecInner (fun r => (scale H) r 1) v) - (1 : ℝ) / 6) =
        Complex.normSq (vecInner (fun r => (scale H) r 1) (dephasedFlatProj v)) - (1 : ℝ) / 6 := by
      ring
    rwa [hsum] at h1
  have h9δ : 9 * (δ : ℝ) ≤ (1 : ℝ) / 9 := by
    have h : δ ≤ 1 / 81 := le_trans hδle (by norm_num)
    have hR : (δ : ℝ) ≤ (1 : ℝ) / 81 := by simpa using (Rat.cast_le (K := ℝ).mpr h)
    linarith
  linarith

end
end MUB
