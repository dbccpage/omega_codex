import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.SymmetricSquareMatrix
open scoped Matrix
open DworkFamily.St RegularReciprocity
noncomputable section
namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.SymmetricSquareMatrix NonPolarizableAndCovers.TensorSquareSplittingPairing NonPolarizableAndCovers.StableQuadraticForm NonPolarizableAndCovers.DihedralRankTwo

theorem rankTwoSymmetricSquareAlgebra_holds : RankTwoSymmetricSquareAlgebra := by
  intro p _ F ρ hF hρ hirr
  refine ⟨symRep ρ, detCh ρ, fun g => rfl, isRep_sym hρ, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨tEquiv, fun g hg v b => ?_⟩
    cases b
    · exact tens_false hτ hg v
    · exact tens_true hτ hg v
  · intro χ c X hX
    exact pair_sym χ c X hX
  · by_cases hS : St.Irr F (symRep ρ)
    · exact Or.inl hS
    right
    have hS' : ∃ V, St.Stab F (symRep ρ) V ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
      by_contra e
      apply hS
      intro V hV
      by_contra e'
      exact e ⟨V, hV, fun h => e' (Or.inl h), fun h => e' (Or.inr h)⟩
    obtain ⟨V, hV, h0, h1⟩ := hS'
    let T : Set (Matrix (Fin 2) (Fin 2) (Ql p)) := {A | ∃ g ∈ Gal F, (ρ g).val = A}
    have hT : ∀ A ∈ T, A.det ≠ 0 := by
      rintro A ⟨g, -, rfl⟩; exact (Matrix.GeneralLinearGroup.det (ρ g)).ne_zero
    have hVT : ∀ A ∈ T, ∀ v ∈ V, symM A *ᵥ v ∈ V := by
      rintro A ⟨g, hg, rfl⟩ v hv; exact hV g hg v hv
    obtain ⟨Q, hQ0, hs, hf⟩ := form_of_stable T hT V hVT h0 h1
    obtain ⟨P, hP, hmono⟩ := mono_exists T hT Q hQ0 hs hf fun W hW =>
      hirr W fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv
    exact dihedral hF hρ hirr hP fun g hg => hmono _ ⟨g, hg, rfl⟩

end NonPolarizableAndCovers
