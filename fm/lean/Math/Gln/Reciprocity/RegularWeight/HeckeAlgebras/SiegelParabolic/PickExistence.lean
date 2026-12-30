import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace Classicality
namespace T
namespace SlowGrowthMonotone

theorem slow_mono {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {n₀ n₁ : ℕ → ℕ}
    (hle : ∀ k, n₁ k ≤ n₀ k) (h : Slow Λ n₀) : Slow Λ n₁ := fun n =>
  (h n).imp id fun h' => le_trans (hle _) h'

theorem l_mem {l : ℕ} [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] (J : Ideal A)
    (hJ : ∀ o : OE E, ‖(o : AutomorphyLiftingStatement.Ql l)‖ < 1 → algebraMap _ A o ∈ J) : (l : A) ∈ J := by
  have h := hJ (l : OE E) (by
    have e : (((l : OE E)) : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (l : ℚ_[l]) := by simp
    rw [e, norm_algebraMap']
    exact Padic.norm_p_lt_one)
  simpa using h

end SlowGrowthMonotone

theorem packageOfSlowGrowth_holds : PackageOfSlowGrowth := by
  intro hC hP l _ h
  obtain ⟨n₁, h₁⟩ := hC l h
  obtain ⟨n₂, h₂⟩ := hP l h
  refine ⟨fun k => max k (max (n₁ k) (n₂ k)), ?_⟩
  intro E hE A _ _ J η F _ _ q U Λ hη hJ hS
  have hl := SlowGrowthMonotone.l_mem E A J hJ
  refine ⟨fun n => (hS n).imp id fun h' => ?_, ?_⟩
  · exact Ideal.pow_le_pow_right (le_trans (le_max_left _ _) h') (Ideal.pow_mem_pow hl n)
  · intro m ℋ Γ Z _ _ _ _ _ 𝒬 c hm hT hc
    obtain ⟨𝒞, e, hCe⟩ := h₁ E hE A J η F q m U Λ ℋ Γ Z 𝒬 hη hJ hm
      (SlowGrowthMonotone.slow_mono (fun k => le_trans (le_max_left _ _) (le_max_right _ _)) hS) hT
    obtain ⟨Pk, -⟩ := h₂ E hE A J η F q m U Λ ℋ Γ Z 𝒬 hη hJ hm
      (SlowGrowthMonotone.slow_mono (fun k => le_trans (le_max_right _ _) (le_max_right _ _)) hS) hT 𝒞 e hCe c hc
    exact ⟨Pk⟩

end T
end Classicality
