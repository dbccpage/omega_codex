import Mathlib
import Gln.AbelianVarieties.IsogenyEstimate.Statement
import Gln.AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import Gln.ZilberPink.Modular.ModularTorusHeights.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.H0Heights

open IntermediateField

noncomputable section

theorem mul_le_aux (u v : ℂ) (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v) :
    IsogenyEstimate.hgt (u * v) ≤ IsogenyEstimate.hgt u + IsogenyEstimate.hgt v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp hv
  have hSint : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin hSint
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : IsogenyEstimate.hgt u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : IsogenyEstimate.hgt v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : IsogenyEstimate.hgt (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    IsogenyEstimate.G.HeightsAndIsogenyEstimateStep.logHeight_map_eq_div_finrank (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end ZilberPinkModular.MixedModularTorusHeights.H0Heights

namespace ZilberPinkModular.MixedModularTorusHeights

theorem heightMulLe_holds : ZilberPinkModular.MixedModularTorusHeights.HeightMulLe :=
  fun u v hu hv => ZilberPinkModular.MixedModularTorusHeights.H0Heights.mul_le_aux u v hu hv

end ZilberPinkModular.MixedModularTorusHeights
