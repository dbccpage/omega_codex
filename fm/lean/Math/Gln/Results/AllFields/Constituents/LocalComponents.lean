import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection

set_option autoImplicit false

open NumberField

namespace SectionsAndComplements.Close.Gs.Con
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv Quo)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule HasDeterminantExponent InfinitePlaceQuotientCondition AtI)
open LocalHarmonicAnalysis.Jac (Inv sub)
open InducedModule

variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
  {V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i))} (hi : IsIrreducibleAdelicSubquotient V₀ V₁) (p : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i))
  (hp : ∀ a ∈ globalInducedModule π, p a ∈ V₁) (lt : globalInducedModule π ⊓ V₀.comap p < globalInducedModule π)
include hi hp lt

open IsotypicModuleQuotient in
theorem loc_move (le : V₁ ≤ globalInducedModule π) (v : Pl K) (c : ∀ g, ∀ a ∈ globalInducedModule π, p (rt (finitePlaceEmbeddingGL v g) a) = rt (finitePlaceEmbeddingGL v g) (p a)) :
    ∃ ρ : Rp (GLv (Fin (∑ i, m i)) v), ρ.Good ∧ IsSubquotientLocalComponent V₀ V₁ v ρ.π ∧ Quo (localInducedModule π h v) ρ := by
  have hSp := finSp K r m h π v
  have hFin : ∀ f ∈ V₁, Fin' f := fun f hf => (((ind0 K r m h π).1 f).1 (le hf)).1
  have h0 : Inv (localRightTranslationRep v) V₀ := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hi.1 g a ha
  have h1 : Inv (localRightTranslationRep v) V₁ := fun g a ha => AutomorphicRepComparison.LocalComponent.rtF hi.2.1 g a ha
  have hsm1 := smV (v := v) placeStructure_holds hFin
  have hsmS : ∀ φ ∈ V₁, RankinSelbergTheory.Sm φ := fun φ hφ => (hFin φ hφ).sm
  obtain ⟨N', hN, hirr, hsmo, -⟩ := master h0 h1 hi.2.2.1 hsm1 (invariant_smoothInduction (β := blks h) (ρ := locR π h v))
    (smoothInduction_le_smoothVectors (β := blks h) (ρ := locR π h v)) (exJ hsm1 invariant_smoothInduction (finiteDimensional_fixed_smoothInduction (InducedIrreducibleQuotient.good_localComponent h π v))) (dop_irreducible_of_irrS hi hsmS h0 h1) (dop_comm_of_inv h0 h1) (cover hSp le)
  have := hirr.1
  obtain ⟨α, hα, hα0⟩ := quo_alpha hSp lt
  obtain ⟨T, hT⟩ := exists_equivariant_surjection_subquotient (α := p ∘ₗ α) h0 h1 hN hirr (dop_irreducible_of_irrS hi hsmS h0 h1) (dop_comm_of_inv h0 h1) (invariant_smoothInduction (β := blks h) (ρ := locR π h v))
    (fun g F hF => (congrArg p ((hα F hF).2 g)).trans (c g _ (hα F hF).1)) (by rintro _ ⟨F, hF, rfl⟩; exact hp _ (hα F hF).1)
    fun z => hα0 (by rintro _ ⟨F, hF, rfl⟩; exact ⟨(hα F hF).1, z ⟨F, hF, rfl⟩⟩)
  exact ⟨⟨N', sub _ N' hN⟩, ⟨hsmo, hirr⟩, lift_of h0 h1 hN, T, hT.1, hT.2⟩

include h in
theorem inf_move (x : Fin r → ℝ) (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x)
    (cL : AtI fun _ _ j => ∀ X, ∀ a ∈ globalInducedModule π, p (lieDerivativeAlong j X a) = lieDerivativeAlong j X (p a))
    (cK : ∀ k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K _, ∀ a ∈ globalInducedModule π, p (rt ((k, 1) : GK K _) a) = rt ((k, 1) : GK K _) (p a)) (w) : InfinitePlaceQuotientCondition π V₀ V₁ w := by
  have sI : IsAdelicLieCompactSubmodule (globalInducedModule π) := indSt K r m h π
  obtain ⟨hR, hC⟩ := (infA K r m h π).2 _ hx ha _ lt
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨β, a, ε, hc, he, hv, -, hr⟩ := hR ⟨w, hw⟩
    have hr' : SubquotientReceivesModule V₀ V₁ (jR ⟨w, hw⟩) (realStandardModule β a ε) := UnitarySumConstituent.recv hp
      (fun k hk a b => ⟨(InducedIrreducibleQuotient.stable_real_place sI _ a b).1 k hk, cK _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 (((placeStructure_holds K).1.1 ⟨w, hw⟩).kJ _ k hk)).1 a b⟩)
      (fun X a b => ⟨(InducedIrreducibleQuotient.stable_real_place sI _ a b).2 X, cL.1 _ X a b⟩) hr
    obtain ⟨N, hN, gN, hM⟩ := quotientMapComposition_holds ℝ _ (GK K _) (jR ⟨w, hw⟩) V₀ V₁ (realStandardModule β a ε) (StandardModuleBlocks.isGK_stdR β a ε) (InducedIrreducibleQuotient.stable_real_place hi.1 _) hr'
    obtain ⟨β', a', ε', hc', ha', he', hq⟩ := t5R _ β a ε hc hv N hN gN
    exact ⟨β', a', ε', hc', ha', he.symm.trans he', hM _ hq⟩
  · obtain ⟨a, he, hv, hr⟩ := hC ⟨w, hw⟩
    have gk : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ AutomorphicRepresentationsGL.Loc.isGK_span_prin
    have hr' : SubquotientReceivesModule V₀ V₁ (jC ⟨w, hw⟩) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := UnitarySumConstituent.recv hp
      (fun k hk a b => ⟨(InducedIrreducibleQuotient.stable_complex_place sI _ a b).1 k hk, cK _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 (((placeStructure_holds K).1.2 ⟨w, hw⟩).kJ _ k hk)).1 a b⟩)
      (fun X a b => ⟨(InducedIrreducibleQuotient.stable_complex_place sI _ a b).2 X, (cL.2 _).1 X a b⟩) hr
    obtain ⟨N, hN, gN, hM⟩ := quotientMapComposition_holds ℂ _ (GK K _) (jC ⟨w, hw⟩) V₀ V₁ _ gk (InducedIrreducibleQuotient.stable_complex_place hi.1 _) hr'
    obtain ⟨a', ha', he', hq⟩ := t5C _ a hv N hN gN
    exact ⟨a', ha', he.symm.trans he', hM _ hq⟩

end SectionsAndComplements.Close.Gs.Con
