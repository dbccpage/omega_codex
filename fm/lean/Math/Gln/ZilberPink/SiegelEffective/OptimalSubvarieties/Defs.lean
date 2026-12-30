import Gln.ZilberPink.SiegelEffective.IntermediateStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink MvPolynomial
structure SiegelBackgroundResults : Prop where
  fL2 : SiegelZilberPink.L2
  fL5 : SiegelZilberPink.L5
  fL9 : SiegelZilberPink.L9
  specialDomainsAdmissible₂ : SiegelZilberPink.SpecialDomainsAdmissible
  lieTransportOfStructure₂ : SiegelZilberPink.LieTransportOfStructure
  filtrationPreservingCriterion₂ : SiegelZilberPink.FiltrationPreservingCriterion
  fLemS : SiegelZilberPink.ReducedIntegralTensorBound
  fA2 : SiegelZilberPink.A2
  goodLevelExists₃ : SiegelZilberPink.GoodLevelExists
  specializationFact : SiegelZilberPink.F.HomExtensionNonvanishing
  fK1 : SiegelZilberPink.F.K1
  fK2 : SiegelZilberPink.F.K2
  fK3 : SiegelZilberPink.F.K3
  fKR : SiegelZilberPink.F.KrullDimensionRank
  fN1 : SiegelZilberPink.F.N1
  fP2 : SiegelZilberPink.F.P2
  fP3 : SiegelZilberPink.F.P3
  fP6 : SiegelZilberPink.F.P6
  automorphismFact : SiegelZilberPink.F.ComplexAutomorphismExtension₂
  complexAutOfAlgIndependent₂ : SiegelZilberPink.F.ComplexAutOfAlgIndependent
  firstAuxiliaryFact : SiegelZilberPink.MOD
  secondAuxiliaryFact : SiegelZilberPink.T0s
  fT2 : SiegelZilberPink.T2
  fT3 : SiegelZilberPink.T3
  closedSetFormsComparison₂ : SiegelZilberPink.ClosedSetFormsComparison
  fTS : SiegelZilberPink.CMPointsDenseAlgebraic

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def IsCutOutByForms (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, Form K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def SpecialDimensionCountBound (sp : A → Set A) (Cx : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, IsCutOutByForms X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.fm θ) (sp p) = r ∧ ∃ N ≤ T, Cx (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, Par (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.Jump X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem IsCutOutByForms.closed {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : IsCutOutByForms X θ K δ V) (hK : K ⊆ K') :
    F.Closed X (F.formsOver θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem IsCutOutByForms.fibre {K : Set ℂ} {δ : ℕ} {V : Set A} (h : IsCutOutByForms X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : IsCutOutByForms X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end SiegelEffective
