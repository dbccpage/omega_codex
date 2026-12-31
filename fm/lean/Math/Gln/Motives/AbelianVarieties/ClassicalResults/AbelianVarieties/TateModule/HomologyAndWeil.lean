import Gln.Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricSteps
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open CategoryTheory Filter ShtukaTheory.Abelian
open Weights.Statement (NumberFieldGaloisGroup Place IsFrobeniusAt χ)

theorem homology_and_weil_holds : MainClauses.AbelianCuspForms.PremisesFromStepsConjunction :=
  MainClauses.AbelianCuspForms.premises_of_tree (MainClauses.AbelianCuspForms.tree_of MainClauses.AbelianCuspForms.fromFermatFiles) MainClauses.AbelianCuspForms.premisesFromTree

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem homology : ∃ (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), topologicalKrullDim A.X.left = g ∧
    ∀ (ℓ) [Fact ℓ.Prime], ∃ (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])) (S : TateModule A ρ),
      Weights.Statement.IsContinuous ρ ∧ ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin' := by
  obtain ⟨g, r, hg, H⟩ := homology_and_weil_holds.homology K (MainClauses.AbelianCuspForms.Bridge.toCol A)
  refine ⟨g, r, hg, ?_⟩
  intro ℓ _
  obtain ⟨ρ, S, hc, hS⟩ := H ℓ
  exact ⟨ρ, ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩, hc, hS⟩

theorem weil (φ : A.X ⟶ A.X) [IsMonHom φ] : ∀ᶠ v : Place K in cofinite, ∃ t : ℤ,
    ∀ (ℓ) [Fact ℓ.Prime] (n) (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ) (f σ),
      ↑ℓ ∉ v.asIdeal → S.Induces S φ f → IsFrobeniusAt v σ → LinearMap.trace _ _ (f * ρ σ) = t := by
  refine (homology_and_weil_holds.weil K (MainClauses.AbelianCuspForms.Bridge.toCol A)).mono ?_
  rintro v ⟨_, t, -, H⟩
  refine ⟨t φ 1, ?_⟩
  intro ℓ _ n ρ S f σ hℓ hf hσ
  have h := ((H ℓ n ρ (MainClauses.AbelianCuspForms.Bridge.tateToCol S) hℓ).2 σ hσ).2 φ f 1 ‹IsMonHom φ› hf
  rwa [pow_one] at h

end AbelianMotives.ClassicalResults₂
