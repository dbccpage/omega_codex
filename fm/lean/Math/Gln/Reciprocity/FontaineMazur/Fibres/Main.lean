import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Main
import Gln.Reciprocity.FontaineMazur.Fibres.StepMarkings

namespace FontaineMazurTheory.Fibres

theorem hasFibres_of_hasCurve (C : ℝ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] [SheetGroup K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}
    {μ : Cover.FrobeniusLaw K} {U : Cover.Places P μ} {Q : Cover.Form K} {G : Ground Λ} {γ : ℝ},
    G.HasCurve U Q → (∀ p g, V p g = U.above p {g}) → HasConductor Q C γ → 2 ≤ γ →
    (∀ p ∈ bad, (p : ℝ) ≤ γ) → HasFibres V G.toBundle C' γ := by
  obtain ⟨C₁, h₁⟩ := hasJets_of_isCurve C
  obtain ⟨C₂, h₂⟩ := hasFibres_of_hasJets C₁
  refine ⟨C₂, ?_⟩
  intro Λ K _ _ _ P bad law V μ U Q G γ ⟨S, curve⟩ eq conductor two le
  exact h₂ G.dim_eq G.dim_eq G.tensor two le (h₁ curve eq conductor two)

end FontaineMazurTheory.Fibres
