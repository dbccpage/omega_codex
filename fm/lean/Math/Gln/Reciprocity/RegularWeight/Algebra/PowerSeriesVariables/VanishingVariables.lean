import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Span
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries

variable {σ O : Type} [CommRing O]

def exponentVanishesOn (V : Finset σ) (m : σ →₀ ℕ) : Prop := ∀ s ∈ V, m s = 0

theorem exponentVanishesOn_zero (V : Finset σ) : exponentVanishesOn V 0 := fun _ _ => rfl

theorem exponentVanishesOn_add {V : Finset σ} {p q : σ →₀ ℕ} : exponentVanishesOn V (p + q) ↔ exponentVanishesOn V p ∧ exponentVanishesOn V q := by
  constructor
  · intro h; exact ⟨fun s hs => by have := h s hs; simp at this; omega,
      fun s hs => by have := h s hs; simp at this; omega⟩
  · rintro ⟨h1, h2⟩ s hs; simp [h1 s hs, h2 s hs]

open Classical in
def setVariablesZeroFun (V : Finset σ) (f : MvPowerSeries σ O) : MvPowerSeries σ O :=
  fun m => if exponentVanishesOn V m then coeff m f else 0

open Classical in
theorem coeff_setVariablesZeroFun (V : Finset σ) (f : MvPowerSeries σ O) (m : σ →₀ ℕ) :
    coeff m (setVariablesZeroFun V f) = if exponentVanishesOn V m then coeff m f else 0 := rfl

open Classical in
def setVariablesZero (V : Finset σ) : MvPowerSeries σ O →+* MvPowerSeries σ O where
  toFun := setVariablesZeroFun V
  map_one' := by
    ext m
    rw [coeff_setVariablesZeroFun]
    split_ifs with h
    · rfl
    · rw [coeff_one, if_neg]
      rintro rfl; exact h (exponentVanishesOn_zero V)
  map_zero' := by ext m; rw [coeff_setVariablesZeroFun]; simp
  map_add' f g := by ext m; simp only [coeff_setVariablesZeroFun, map_add]; split_ifs <;> simp
  map_mul' f g := by
    ext m
    rw [coeff_setVariablesZeroFun, coeff_mul, coeff_mul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp] at h
      rw [coeff_setVariablesZeroFun, coeff_setVariablesZeroFun, if_pos (exponentVanishesOn_add.1 h).1, if_pos (exponentVanishesOn_add.1 h).2]
    · symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_setVariablesZeroFun, coeff_setVariablesZeroFun]
      split_ifs with h1 h2
      · exact absurd (hp ▸ exponentVanishesOn_add.2 ⟨h1, h2⟩) h
      all_goals simp

theorem coeff_setVariablesZero (V : Finset σ) (f : MvPowerSeries σ O) (m : σ →₀ ℕ) [Decidable (exponentVanishesOn V m)] :
    coeff m (setVariablesZero V f) = if exponentVanishesOn V m then coeff m f else 0 := by
  show coeff m (setVariablesZeroFun V f) = _
  rw [coeff_setVariablesZeroFun]; congr 1

theorem setVariablesZero_C (V : Finset σ) (c : O) : setVariablesZero V (C c) = C c := by
  classical
  ext m
  rw [coeff_setVariablesZero, coeff_C]
  by_cases h2 : m = 0
  · subst h2; simp [exponentVanishesOn_zero]
  · simp [h2]

theorem setVariablesZero_X (V : Finset σ) (s : σ) [DecidableEq σ] :
    setVariablesZero V (X s : MvPowerSeries σ O) = if s ∈ V then 0 else X s := by
  classical
  ext m
  rw [coeff_setVariablesZero, coeff_X]
  by_cases hs : s ∈ V
  · rw [if_pos hs]
    by_cases h2 : m = Finsupp.single s 1
    · subst h2
      have : ¬ exponentVanishesOn V (Finsupp.single s 1) := fun h => by simpa using h s hs
      simp [this]
    · simp [h2]
  · rw [if_neg hs]
    by_cases h2 : m = Finsupp.single s 1
    · subst h2
      have : exponentVanishesOn V (Finsupp.single s 1) := fun t ht => by
        rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hs ht
      simp [this]
    · simp [h2, coeff_X]

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace ShiftedPointRestriction
open MvPowerSeries

variable {σ O : Type} [CommRing O]

theorem memSpan [DecidableEq σ] (V : Finset σ) (g : MvPowerSeries σ O)
    (hg : ∀ m, exponentVanishesOn V m → coeff m g = 0) :
    g ∈ Ideal.span ((fun s => (X s : MvPowerSeries σ O)) '' (V : Set σ)) := by
  classical
  induction V using Finset.induction_on generalizing g with
  | empty =>
    have : g = 0 := by
      ext m; simpa using hg m (fun s hs => absurd hs (Finset.notMem_empty s))
    rw [this]; exact Ideal.zero_mem _
  | insert v V hv ih =>
    have h1 : (X v : MvPowerSeries σ O) ∣ g - setVariablesZero {v} g := by
      rw [X_dvd_iff]
      intro m hm
      rw [map_sub, coeff_setVariablesZero, if_pos (show exponentVanishesOn {v} m from fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; exact hm)]
      simp
    obtain ⟨q, hq⟩ := h1
    have h2 : setVariablesZero {v} g ∈ Ideal.span ((fun s => (X s : MvPowerSeries σ O)) '' (V : Set σ)) := by
      refine ih _ fun m hm => ?_
      rw [coeff_setVariablesZero]
      split_ifs with h
      · apply hg
        intro s hs
        rw [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · exact h s (Finset.mem_singleton_self s)
        · exact hm s hs
      · rfl
    have h3 : g = X v * q + setVariablesZero {v} g := by rw [← hq]; ring
    rw [h3]
    apply Ideal.add_mem
    · apply Ideal.mul_mem_right
      apply Ideal.subset_span
      exact ⟨v, by simp, rfl⟩
    · refine Ideal.span_mono (Set.image_mono ?_) h2
      intro s hs; simp only [Finset.coe_insert, Set.mem_insert_iff]; exact Or.inr hs

theorem mem_span_X_of_setVariablesZero_eq_zero [DecidableEq σ] (V : Finset σ) (g : MvPowerSeries σ O) (h : setVariablesZero V g = 0) :
    g ∈ Ideal.span ((fun s => (X s : MvPowerSeries σ O)) '' (V : Set σ)) := by
  classical
  refine memSpan V g fun m hm => ?_
  have := congrArg (coeff m) h
  rwa [coeff_setVariablesZero, if_pos hm, map_zero] at this

end ShiftedPointRestriction
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace VariableZeroRestriction
open MvPowerSeries ChangeOfWeight.ShiftedPointRestriction

variable {σ O : Type} [CommRing O]

def yFree (y : σ) (f : MvPowerSeries σ O) : Prop := ∀ m : σ →₀ ℕ, m y ≠ 0 → coeff m f = 0

def variableCoeffFun (y : σ) (k : ℕ) (f : MvPowerSeries σ O) : MvPowerSeries σ O :=
  fun m => if m y = 0 then coeff (m + Finsupp.single y k) f else 0

theorem coeff_variableCoeffFun (y : σ) (k : ℕ) (f : MvPowerSeries σ O) (m : σ →₀ ℕ) :
    coeff m (variableCoeffFun y k f) = if m y = 0 then coeff (m + Finsupp.single y k) f else 0 := rfl

def variableCoeff (y : σ) (k : ℕ) : MvPowerSeries σ O →+ MvPowerSeries σ O where
  toFun := variableCoeffFun y k
  map_zero' := by ext m; rw [coeff_variableCoeffFun]; simp
  map_add' f g := by
    ext m; rw [map_add, coeff_variableCoeffFun, coeff_variableCoeffFun, coeff_variableCoeffFun]; split_ifs <;> simp

theorem coeff_variableCoeff (y : σ) (k : ℕ) (f : MvPowerSeries σ O) (m : σ →₀ ℕ) :
    coeff m (variableCoeff y k f) = if m y = 0 then coeff (m + Finsupp.single y k) f else 0 := rfl

def ofVariableCoeffs (y : σ) (g : ℕ → MvPowerSeries σ O) : MvPowerSeries σ O :=
  fun m => coeff (Finsupp.erase y m) (g (m y))

theorem coeff_ofVariableCoeffs (y : σ) (g : ℕ → MvPowerSeries σ O) (m : σ →₀ ℕ) :
    coeff m (ofVariableCoeffs y g) = coeff (Finsupp.erase y m) (g (m y)) := rfl

theorem yFree_variableCoeff (y : σ) (k : ℕ) (f : MvPowerSeries σ O) : yFree y (variableCoeff y k f) := by
  intro m hm; rw [coeff_variableCoeff, if_neg hm]

theorem ofVariableCoeffs_variableCoeff (y : σ) (f : MvPowerSeries σ O) : ofVariableCoeffs y (fun k => variableCoeff y k f) = f := by
  ext m
  rw [coeff_ofVariableCoeffs, coeff_variableCoeff, if_pos (by simp)]
  have e : Finsupp.erase y m + Finsupp.single y (m y) = m := by
    ext s
    by_cases hs : s = y
    · subst hs; simp
    · simp [Finsupp.erase_ne hs, Finsupp.single_apply, Ne.symm hs]
  rw [e]

theorem variable_coeff_assemble_eq_setVarsZero (y : σ) (g : ℕ → MvPowerSeries σ O) (k : ℕ) :
    variableCoeff y k (ofVariableCoeffs y g) = setVariablesZero {y} (g k) := by
  classical
  ext m
  rw [coeff_variableCoeff, coeff_setVariablesZero]
  by_cases h : m y = 0
  · rw [if_pos h, if_pos (by simp [exponentVanishesOn, h]), coeff_ofVariableCoeffs]
    have hk : (m + Finsupp.single y k) y = k := by simp [h]
    have e : Finsupp.erase y (m + Finsupp.single y k) = m := by
      ext s
      by_cases hs : s = y
      · subst hs; simp [h]
      · simp [Finsupp.erase_ne hs, Finsupp.single_apply, Ne.symm hs]
    rw [hk, e]
  · rw [if_neg h, if_neg (by simpa [exponentVanishesOn] using h)]

theorem variable_coeff_zero_eq_setVarsZero (y : σ) (f : MvPowerSeries σ O) : variableCoeff y 0 f = setVariablesZero {y} f := by
  classical
  ext m
  rw [coeff_variableCoeff, coeff_setVariablesZero]
  by_cases h : m y = 0
  · rw [if_pos h, if_pos (by simp [exponentVanishesOn, h])]; simp
  · rw [if_neg h, if_neg (by simpa [exponentVanishesOn] using h)]

theorem variable_coeff_X_mul (y : σ) (k : ℕ) (f : MvPowerSeries σ O) :
    variableCoeff y k (X y * f) = if k = 0 then 0 else variableCoeff y (k - 1) f := by
  ext m
  rw [coeff_variableCoeff, show (X y : MvPowerSeries σ O) = monomial (Finsupp.single y 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases hm : m y = 0
  · rw [if_pos hm]
    by_cases hk : k = 0
    · subst hk
      rw [if_neg, if_pos rfl, map_zero]
      intro hle
      have := hle y
      simp [hm] at this
    · rw [if_pos, if_neg hk, one_mul, coeff_variableCoeff, if_pos hm]
      · have e : m + Finsupp.single y k - Finsupp.single y 1 = m + Finsupp.single y (k - 1) := by
          ext s
          by_cases hs : s = y
          · subst hs; simp [hm] <;> omega
          · simp [Finsupp.single_apply, Ne.symm hs]
        rw [e]
      · intro s
        by_cases hs : s = y
        · subst hs; simp [hm] <;> omega
        · simp [Finsupp.single_apply, Ne.symm hs]
  · rw [if_neg hm]
    split_ifs <;> simp [coeff_variableCoeff, hm]

end VariableZeroRestriction
end ChangeOfWeight
end
end
