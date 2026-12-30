import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.VanishingVariables

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries ChangeOfWeight.ShiftedPointRestriction

variable {σ O : Type} [CommRing O]

theorem variable_coeff_mul_of_variable_free (y : σ) (k : ℕ) {c : MvPowerSeries σ O} (hc : yFree y c) (f : MvPowerSeries σ O) :
    variableCoeff y k (c * f) = c * variableCoeff y k f := by
  classical
  ext m
  rw [coeff_variableCoeff, coeff_mul]
  by_cases hm : m y = 0
  · rw [if_pos hm, coeff_mul]
    let g : (σ →₀ ℕ) × (σ →₀ ℕ) → O := fun q => coeff q.1 c * coeff q.2 f
    have hinj : Function.Injective
        (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => (p.1, p.2 + Finsupp.single y k)) := by
      intro p q h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    symm
    calc ∑ p ∈ Finset.antidiagonal m, coeff p.1 c * coeff p.2 (variableCoeff y k f)
        = ∑ p ∈ Finset.antidiagonal m, g (p.1, p.2 + Finsupp.single y k) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          have h2 : p.2 y = 0 := by
            have := DFunLike.congr_fun hp y
            simp only [Finsupp.coe_add, Pi.add_apply] at this
            omega
          rw [coeff_variableCoeff, if_pos h2]
      _ = ∑ q ∈ (Finset.antidiagonal m).map ⟨_, hinj⟩, g q := by rw [Finset.sum_map]; rfl
      _ = ∑ q ∈ Finset.antidiagonal (m + Finsupp.single y k), g q := by
          refine Finset.sum_subset ?_ ?_
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
            rw [Finset.mem_antidiagonal] at hp ⊢
            simp only [Function.Embedding.coeFn_mk]
            rw [← add_assoc, hp]
          · intro q hq hq'
            rw [Finset.mem_antidiagonal] at hq
            by_cases h1 : q.1 y = 0
            · exfalso
              apply hq'
              have hy : q.2 y = k := by
                have := DFunLike.congr_fun hq y
                simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
                omega
              have hle : Finsupp.single y k ≤ q.2 := by
                intro s
                by_cases hs : s = y
                · subst hs; simp [hy]
                · simp [Finsupp.single_apply, Ne.symm hs]
              refine Finset.mem_map.2 ⟨(q.1, q.2 - Finsupp.single y k), ?_, ?_⟩
              · rw [Finset.mem_antidiagonal]
                ext s
                have := DFunLike.congr_fun hq s
                by_cases hs : s = y
                · subst hs; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
                  simp [hy]; omega
                · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_neg (Ne.symm hs)] at this
                  simp [Finsupp.single_apply, Ne.symm hs]; omega
              · simp only [Function.Embedding.coeFn_mk]
                rw [tsub_add_cancel_of_le hle]
            · show coeff q.1 c * coeff q.2 f = 0
              rw [hc q.1 h1, zero_mul]
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have := DFunLike.congr_fun hp y
    simp only [Finsupp.coe_add, Pi.add_apply] at this
    by_cases h1 : p.1 y = 0
    · rw [coeff_variableCoeff, if_neg (by omega), mul_zero]
    · rw [hc p.1 h1, zero_mul]

theorem yFree_iff (y : σ) (g : MvPowerSeries σ O) : yFree y g ↔ setVariablesZero {y} g = g := by
  classical
  constructor
  · intro h
    ext m
    rw [coeff_setVariablesZero]
    split_ifs with hv
    · rfl
    · exact (h m (by simpa [exponentVanishesOn] using hv)).symm
  · intro h m hm
    rw [← h, coeff_setVariablesZero, if_neg (by simpa [exponentVanishesOn] using hm)]

theorem variable_free_setVarsZero (y : σ) (g : MvPowerSeries σ O) : yFree y (setVariablesZero {y} g) := by
  classical
  intro m hm
  rw [coeff_setVariablesZero, if_neg (by simpa [exponentVanishesOn] using hm)]

theorem setVarsZero_setVarsZero (y : σ) (g : MvPowerSeries σ O) : setVariablesZero {y} (setVariablesZero {y} g) = setVariablesZero {y} g :=
  (yFree_iff y _).1 (variable_free_setVarsZero y g)

theorem sub_setVarsZero_mem_span_X [DecidableEq σ] (y : σ) (f : MvPowerSeries σ O) :
    f - setVariablesZero {y} f ∈ Ideal.span {(X y : MvPowerSeries σ O)} := by
  have := mem_span_X_of_setVariablesZero_eq_zero {y} (f - setVariablesZero {y} f) (by rw [map_sub, setVarsZero_setVarsZero, sub_self])
  simpa using this

theorem yFree_span [DecidableEq σ] (y : σ) {g : MvPowerSeries σ O} (hg : yFree y g)
    (h : g ∈ Ideal.span {(X y : MvPowerSeries σ O)}) : g = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [← (yFree_iff y _).1 hg, map_mul, setVariablesZero_X]
  simp

end VariableZeroRestriction
end ChangeOfWeight
