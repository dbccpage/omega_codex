import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.TorusStatements
import Gln.ForMathlib.Height.Absolute

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix NumberField
open CanonicalThetaHeight (CanonicalThetaHeightLE HasProjectiveHeightLe val)

theorem absLogHeight_le_of_ht {ι : Type} [Finite ι] {x : ι → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : HasProjectiveHeightLe x b) : absLogHeight x ≤ b := by
  obtain ⟨k, _, c, y, hx, hy⟩ := h
  rcases eq_or_ne c 0 with rfl | hc
  · have : x = 0 := funext fun i => by simp [hx]
    rwa [this, absLogHeight_zero]
  · have p : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    rw [← finrank_mul_absLogHeight] at hy
    rw [funext hx, absLogHeight_const_mul _ hc, absLogHeight_coe]
    exact le_of_mul_le_mul_left hy p

theorem house (f3 : F3) (any : CanonicalThetaHeight.ThetaHeightWellDefinedNonneg) : LHouse := by
  intro g Ω χ φ k hP hk hE hr
  have : NumberField k := ⟨⟩
  have H : ∀ h, CanonicalThetaHeightLE Ω h → absLogHeight (fun a : HomologyBasisIndex g → Fin 2 => un Ω φ fun i => ((a i : ℕ) : ℝ) / 2) ≤ h := fun h hh => by
    obtain ⟨h0, h1⟩ := any g Ω h hP hh
    let e := (Fintype.equivFin (HomologyBasisIndex g → Fin 2)).symm
    have h2 := absLogHeight_le_of_ht h0
      (h1 χ φ ⟨2, two_pos, hE.sq⟩ hE.theta _ (fun _ => ()) fun j i => ((e j i : ℕ) : ℚ) / 2)
    rw [← absLogHeight_comp_equiv e]
    refine le_of_eq_of_le (congrArg _ (funext fun j => ?_)) h2
    simp only [un, val, CanonicalThetaHeight.rat, Nat.cast_one, mul_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  obtain ⟨c, hc, y, hy⟩ := k.exists_eq_mul_coe_of_div_mem hr
  have B : ∀ h, CanonicalThetaHeightLE Ω h → Height.logHeight y ≤ Module.finrank ℚ k * h := fun h hh => by
    have := H h hh
    rw [hy, absLogHeight_const_mul _ hc, absLogHeight_coe] at this
    rw [← finrank_mul_absLogHeight]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  obtain ⟨s, s0, hs⟩ : ∃ s : k, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧
      ∀ τ : k →+* ℂ, ‖τ (s * y i)‖ ≤ Real.exp (Height.logHeight y) := by
    rcases eq_or_ne y 0 with y0 | y0
    · refine ⟨1, one_ne_zero, fun i => ?_⟩
      have : 1 * y i = 0 := by simp [y0]
      rw [this]
      exact ⟨isIntegral_zero, fun τ => by rw [map_zero, norm_zero]; exact (Real.exp_pos _).le⟩
    · exact f3 k _ y y0
  refine ⟨s / c, Height.logHeight y, div_ne_zero (by exact_mod_cast s0) hc, Height.logHeight_nonneg y, B, fun a => ?_⟩
  intro x
  have e : x = ((s * y a : k) : ℂ) := by
    change (s : ℂ) / c * _ = s * y a
    rw [congrFun hy a]
    field_simp
  rw [e]
  exact ⟨(s * y a).2, map_isIntegral_int (algebraMap k ℂ) (hs a).1,
    fun σ => (hs a).2 ((σ : ℂ →+* ℂ).comp (algebraMap k ℂ))⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
