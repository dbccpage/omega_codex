import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.RationalHighestWeightModel
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.StableLattice
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
section

open scoped Matrix Classical
open CharactersWithLocalConditions NumberField

noncomputable section
namespace NormFunctor.RationalHighestWeightModels

theorem exists_rational_highestWeight_model {n : ℕ} (a : Fin n → ℤ) (ha : Antitone a) : ∃ (d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ ∧
    ∀ K : Subfield ℂ, ∀ g : GL (Fin n) ℂ, (∀ i j, g.val i j ∈ K) → ∀ i j, ξ g i j ∈ K := by
  obtain ⟨d, ξ, h⟩ := DefiniteUnitaryGroup.tHW n a ha
  obtain ⟨A, Ai, h1, h2, h3⟩ := UnitaryTraceFormula.RationalDefiniteModel.model h
  exact ⟨d, UnitaryBaseChange.Wt.cjH ξ h2 h1, UnitaryBaseChange.Wt.isHW_cjH h2 h1 h, fun K g hg i j => by
    rw [UnitaryBaseChange.Wt.cjH_apply₂]; exact h3 K g hg i j⟩

theorem exists_rational_weight_models {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} (wt : (L →+* ℂ) → Fin m → ℤ) (h : ∀ τ, Antitone (wt τ)) :
    ∃ w : AutomorphicCohomology.GeneralLinearWeight L m, w.a = wt ∧ ∀ i (K : Subfield ℂ) (g : GL (Fin m) ℂ), (∀ u v, g.val u v ∈ K) →
      (∀ p q, w.ξ i g p q ∈ K) ∧ ∀ p q, w.ξ' i g p q ∈ K := by
  choose d ξ hξ hK using fun i : AutomorphicRepresentationsGL.CP L => exists_rational_highestWeight_model (wt (AutomorphicRepresentationsGL.coE i)) (h _)
  choose d' ξ' hξ' hK' using fun i : AutomorphicRepresentationsGL.CP L => exists_rational_highestWeight_model (wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (h _)
  exact ⟨⟨wt, h, d, d', ξ, ξ', hξ, hξ'⟩, rfl, fun i K g hg => ⟨hK i K g hg, hK' i K g hg⟩⟩
end NormFunctor.RationalHighestWeightModels
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open ArithmeticGroupCohomology (GLq IsLev)

noncomputable section
namespace NormFunctor.C

theorem lattice_over_common_field_exists : NormFunctor.C.LatExU := by
  intro L _ _ m l _ ι hm
  obtain ⟨E₁, fd₁, -, hτ⟩ := RationalModelExistence.fldEx (L := L) ι ∅
  refine ⟨E₁, fd₁, fun wt hwt => ?_⟩
  obtain ⟨w, hw, hQ⟩ := RationalHighestWeightModels.exists_rational_weight_models wt hwt
  obtain ⟨⟨W, hAlg, hWe⟩, -⟩ := (AutomorphicCohomology.highestWeightDecomposition_holds L m).2 w
  obtain ⟨R, M, P, hP, hWR⟩ := hAlg
  let ρC : Representation ℂ (GLq L m) (w.δ → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix w.δ w.δ ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp W
  have hρ : ∀ γ v, ρC γ v = W γ *ᵥ v := fun γ v => rfl
  obtain ⟨K₀, hK⟩ := Finite.exists_le fun pq : w.δ × w.δ =>
    ∑ d ∈ (P pq.1 pq.2).support, ‖ι.symm ((P pq.1 pq.2).coeff d)‖
  refine ⟨w.δ → ℂ, inferInstance, inferInstance, ρC, ⟨w, LinearEquiv.refl ℂ _, hw, fun γ v p => ?_⟩,
    fun E hE fd J hJ => ?_⟩
  · rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, hρ, hWe]
    rfl
  · let K : Subfield ℂ := E.toSubfield.comap (ι.symm : ℂ →+* Ql l)
    have mK : ∀ x : ℂ, x ∈ K ↔ ι.symm x ∈ E := fun x => Iff.rfl
    have hτK : ∀ (τ : L →+* ℂ) x, τ x ∈ K := fun τ x => (mK _).2 (hE (hτ τ x))
    have hmem : ∀ (γ : GLq L m) p q, W γ p q ∈ K := by
      intro γ p q
      rw [hWe]
      show (∏ i, _) ∈ K
      refine prod_mem fun i _ => mul_mem ((hQ i K _ fun u v => hτK _ _).1 _ _) ((hQ i K _ fun u v => ?_).2 _ _)
      exact hτK ((starRingEnd ℂ).comp (AutomorphicRepresentationsGL.coE i)) (γ.val u v)
    have hb : ∀ (γ : levelArithmeticSubgroup l J) p q, ι.symm (W γ p q) ∈ E ∧ ‖ι.symm (W γ p q)‖ ≤ K₀ := by
      intro γ p q
      have t1 := RationalModelExistence.entries_mem_and_norm_le (l := l) W R M P hP hWR ι ⊤ (fun _ _ _ => trivial) (fun _ _ => trivial) hJ γ p q
      exact ⟨(mK _).1 (hmem _ p q), t1.2.trans (hK (p, q))⟩
    obtain ⟨d, Wm, e, he⟩ := StableLattice₃.latGen ι E fd (W.comp (levelArithmeticSubgroup l J).subtype) K₀ hb
    exact ⟨d, Wm, e, fun γ v => by rw [hρ]; exact he γ v⟩
end NormFunctor.C
end
end
