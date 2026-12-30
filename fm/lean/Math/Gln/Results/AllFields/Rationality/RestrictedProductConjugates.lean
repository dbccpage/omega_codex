import Gln.Results.AllFields.Rationality.MatrixCoefficients
import Gln.Results.AllFields.Rationality.SemilinearDescent
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (FiniteAdelicGLAwayFrom rationalityField)
open AutomorphicTensorProduct (Pl)
open LocalLanglandsTheory.ConjugatesUnderAutComplex LocalLanglandsTheory.ConjugatesUnderAutComplex.FinPart GhProjector

namespace GhProduct
theorem conjugate {H : Type} [Group H] {ρ ρ' : Rp H} (hρ : SymplecticTransfer.Irred ρ.π) (hρ' : SymplecticTransfer.Irred ρ'.π) {γ : ℂ ≃+* ℂ} {y : ρ.Y} {l : ρ.Y →ₗ[ℂ] ℂ} {y' : ρ'.Y} {l' : ρ'.Y →ₗ[ℂ] ℂ}
    (h1 : l y = 1) (h1' : l' y' = 1) (t : ∀ g, l' (ρ'.π g y') = γ (l (ρ.π g y))) :
    ∃ e : ρ.Y ≃+ ρ'.Y, (∀ (c : ℂ) z, e (c • z) = γ c • e z) ∧ (∀ g z, e (ρ.π g z) = ρ'.π g (e z)) ∧ e y = y' := by
  choose e he using exists_coeff hρ h1 γ t
  choose e' he' using exists_coeff hρ' h1' γ.symm (y' := y) (l' := l) fun g => by simp [t]
  exact ⟨⟨⟨e, e', fun z => eq_of_coeff hρ h1 (by simp [he, he']), fun z => eq_of_coeff hρ' h1' (by simp [he, he'])⟩,
    fun a b => eq_of_coeff hρ' h1' (by simp [he])⟩, fun c z => eq_of_coeff hρ' h1' (z := e _) (z' := _ • e _) (by simp [he]),
    fun g z => eq_of_coeff hρ' h1' (z := e _) (z' := ρ'.π _ (e _)) fun g' => by simpa [he] using (he z (g' * g)).symm,
    eq_of_coeff hρ' h1' (z := e y) fun g => (he y g).trans (t g).symm⟩

theorem pair {F : CharactersWithLocalConditions.Fld} [NumberField F] {n : ℕ} {v : Pl F} {π : Rp (GLv (Fin n) v)} (g : π.Good) : ∃ (y : π.Y) (l : π.Y →ₗ[ℂ] ℂ), l y = 1 ∧
    (π.Sph → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), π.π k y = y ∧ ∀ z, l (π.π k z) = l z) ∧ (IsDefinedOver π (rationalityField π) → ∀ k, l (π.π k y) ∈ rationalityField π) := by
  have := g.2.1
  by_cases s : π.Sph
  · obtain ⟨Φ, L⟩ := sphericalLine g s
    obtain ⟨y, l, e, a, b, c⟩ := id L
    exact ⟨y, l, e, fun _ k hk => ⟨(a y).2 ⟨1, (one_smul _ _).symm⟩ k hk, (b l).2 ⟨1, (one_smul _ _).symm⟩ k hk⟩,
      fun _ k => c k ▸ IntermediateField.subset_adjoin _ _ fun γ d => congrFun (L.unique (L.aut d)) k⟩
  by_cases d : IsDefinedOver π (rationalityField π)
  · obtain ⟨I, b, hb⟩ := d
    obtain ⟨i⟩ := b.index_nonempty
    exact ⟨b i, b.coord i, by simp, fun t => (s t).elim, fun _ k => hb k i i⟩
  · obtain ⟨y, y0⟩ := exists_ne (0 : π.Y)
    obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℂ y0
    exact ⟨y, l, e, fun t => (s t).elim, fun t => (d t).elim⟩
end GhProduct

open GhProduct in
theorem product : St_product := fun F _ n σ ρ pos good ae h => by
  choose y l one sph rat using fun v => pair (good v)
  obtain ⟨Y, L, L0, L1⟩ := coefficient F n σ ρ y l pos good h one (ae.mono sph)
  have L2 (γ : ℂ ≃+* ℂ) g : γ (L (ρ.π g Y)) = ∏ᶠ v, γ (l v ((σ v).π (pr v g) (y v))) := (congrArg γ (L1 g)).trans (γ.toMulEquiv.map_finprod _)
  refine ⟨fun γ σ' ρ' a => ?_, fun σ' good' h' v => ?_, fun E _ d => ?_⟩
  · have good' v : (σ' v).Good := goodLocal (a v) (good v)
    choose e he hg using a
    refine ⟨fun h' => ?_, fun ⟨E, E1, E2⟩ => ⟨goodGlobal ⟨E, E1, E2⟩ h.1, fun v => ?_⟩⟩
    · have (v : Pl F) : ∃ l₁ : (σ' v).Y →ₗ[ℂ] ℂ, ∀ z, l₁ (e v z) = γ (l v z) :=
        ⟨pull γ.symm (e v).symm (fun c z => (e v).injective (by simp [he])) (l v), fun z => congrArg (fun t => γ (l v t)) ((e v).symm_apply_apply z)⟩
      choose l' hl using this
      obtain ⟨Y', L', M0, M1⟩ := coefficient F n σ' ρ' (fun v => e v (y v)) l' pos good' h' (fun v => by rw [hl, one, map_one])
        (ae.mono fun v s k hk => ⟨by rw [← hg, (sph v s k hk).1], (e v).surjective.forall.2 fun z => by rw [← hg, hl, hl, (sph v s k hk).2]⟩)
      obtain ⟨E, E1, E2, -⟩ := conjugate h.1.2 h'.1.2 (γ := γ) L0 M0 fun g => by simp only [M1, L2, ← hg, hl]
      exact ⟨E, E1, E2⟩
    · obtain ⟨j, j0, hj⟩ := h.2 v
      obtain ⟨i, hi⟩ : ∃ i : (σ' v).Y →ₗ[ℂ] ρ'.Y, ∀ z, i (e v z) = E (j z) :=
        ⟨⟨⟨fun z => E (j ((e v).symm z)), by simp⟩, γ.surjective.forall.2 fun c => (e v).surjective.forall.2 fun z => by simp [← he, E1]⟩,
          fun z => congrArg (fun t => E (j t)) ((e v).symm_apply_apply z)⟩
      exact ⟨i, fun c => j0 (LinearMap.ext fun z => E.map_eq_zero_iff.1 (by rw [← hi, c]; rfl)),
        fun g => (e v).surjective.forall.2 fun z => by rw [← hg, hi, hi, hj, E2]⟩
  · obtain ⟨j, j0, hj⟩ := h'.2 v
    obtain ⟨x, x0⟩ := not_forall.1 (mt LinearMap.ext j0)
    obtain ⟨p, p1, p2⟩ := (isotypic h v).separate (good v).2 _ x0
    exact AutomorphicRepresentationsGL.Loc.RIso.symm (AutomorphicRepresentationsGL.Loc.iso_of_irreducible_of_ne_zero (good' v).2 (good v).2 (p ∘ₗ j) (fun c => p2 (LinearMap.congr_fun c x)) fun g z => (congrArg p (hj g z)).trans (p1 g _))
  · refine definedOver_of_fixed h.1.2 (y := Y) (fun c => by simp [c] at L0) {γ | ∀ a ∈ E, γ a = a} E (fun a => ReciprocityAllWeights.GaloisConjugates.mem_of_fixed ReciprocityAllWeights.GaloisConjugates.extension E) fun γ hγ => ?_
    obtain ⟨e, he⟩ := conjugate h.1.2 h.1.2 (γ := γ) L0 L0 fun g => by
      rw [L2, L1]; exact finprod_congr fun v => (hγ _ ((d v).1 (rat v (d v).2 _))).symm
    exact ⟨e.toAddMonoidHom, he⟩

end SectionsAndComplements.Close.RationalityOfParameters
