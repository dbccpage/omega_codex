import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Window
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.StepMarkings
import Gln.Reciprocity.FontaineMazur.Fibres.Main

namespace FontaineMazurTheory.Fibres

theorem hasVariation_of_hasCurve (C : ℝ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}
    {μ : Cover.FrobeniusLaw K} {U : Cover.Places P μ} {Q : Cover.Form K} {G : Ground Λ} {γ : ℝ},
    G.HasCurve U Q → (∀ p g, V p g = U.above p {g}) → HasConductor Q C γ → 2 ≤ γ →
    (∀ p ∈ bad, (p : ℝ) ≤ γ) → HasVariation V G.toBundle C' γ := by
  obtain ⟨C₁, h₁⟩ := hasFibres_of_hasCurve C
  obtain ⟨C₂, one_le, h₂⟩ := hasWindows_of_isCurve C
  obtain ⟨C₃, h₃⟩ := hasVariation_of_hasWindows C₁ C₂ one_le
  refine ⟨C₃, ?_⟩
  intro Λ K _ _ _ P bad law V μ U Q G γ ⟨S, curve⟩ eq conductor two le
  exact h₃ G.dim_eq G.dim_eq G.tensor two le (h₁ ⟨S, curve⟩ eq conductor two le) (h₂ curve eq conductor two)

end FontaineMazurTheory.Fibres
