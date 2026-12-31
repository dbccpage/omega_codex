import Gln.GaussianModel.SteinbergRankThree.Labels.CutAxioms
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Gln.GaussianModel.MaassForms.AdicConstants.FieldExtension

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory
open scoped Pointwise

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] {Ω : Lin} [Tensor Ω]

variable (H) in
structure Separates (k : SubField Ω) (ρ : Γ → SitedFieldEmbedding Ω Ω) : Prop where
  packings : k.HasPackings
  swaps : k.Swaps ⊤
  one : ρ 1 = .id Ω
  mul (γ δ) : ρ (γ * δ) = (ρ δ).comp (ρ γ)
  fix {ι : Type} [Finite ι] (γ) {X : Ω.Sub ι} : k X → ρ γ X = X
  separate {g g' : H} : g ≠ g' → ∃ A : H → Ω.Sub Unit, Continuous A ∧ (∀ γ g, ρ γ (A (γ • g)) = A g) ∧ A g ≠ A g'

class NormalBases : Prop where
  out {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] [Transversal Γ H] {Ω : Lin} [Tensor Ω] [Complete Ω]
    {k : SubField Ω} {ρ : Γ → SitedFieldEmbedding Ω Ω} {Z₀ : Set H} {e : Set H → Ω.Map Unit Unit} (s : Finset Γ) (𝒵 : Finset (Set H)) {ε : ℝ} :
    Separates H k ρ → IsWindow Z₀ → IsCut (fun a : Ω.Map Unit Unit => rk a.range) (ProbabilityTheory.cond volume Z₀) e → (∀ Z, k (e Z).graph) → 0 < ε →
      ∃ c : Γ → Ω.Map Unit Unit, rk (c 1 - 1).range ≤ ε ∧ ∀ γ ∈ s,
        (∀ Z ∈ 𝒵, MeasurableSet Z → rk (c γ * e Z - e (γ • Z) * c γ).range ≤ ε) ∧
          ∀ δ ∈ s, rk ((ρ δ).onMap (c γ) * c δ - c (γ * δ) * e (δ⁻¹ • Z₀)).range ≤ ε

end SteinbergRankThree
