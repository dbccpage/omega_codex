import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial KaehlerDifferential
open scoped TensorProduct

theorem exists_linearMap_residue {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (N : Submodule A M) (hN : N ≠ ⊤) :
    ∃ (m : Ideal A) (_ : m.IsMaximal) (φ : M →ₗ[A] A ⧸ m), φ ≠ 0 ∧ ∀ x ∈ N, φ x = 0 := by
  obtain ⟨Q, hQ, hNQ⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hQ)
  refine ⟨m, hm, e.toLinearMap ∘ₗ Q.mkQ, fun h => hQ.1 (eq_top_iff.mpr fun x _ => ?_), fun x hx => ?_⟩
  · simpa using LinearMap.congr_fun h x
  · simpa using hNQ hx

theorem bijective_of_residue {A F M : Type} [CommRing A] [AddCommGroup F] [Module A F] [Module.Finite A F]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] (π : F →ₗ[A] M)
    (h : ∀ m : Ideal A, m.IsMaximal → Function.Bijective fun D : M →ₗ[A] A ⧸ m => D ∘ₗ π) : Function.Bijective π := by
  have hs : Function.Surjective π := by
    rw [← LinearMap.range_eq_top]
    by_contra hN
    obtain ⟨m, hm, φ, hφ, h0⟩ := exists_linearMap_residue _ hN
    exact hφ ((h m hm).1 (LinearMap.ext fun x => by simpa using h0 _ ⟨x, rfl⟩))
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property π LinearMap.id hs
  have hss : Function.Surjective s := by
    rw [← LinearMap.range_eq_top]
    by_contra hN
    obtain ⟨m, hm, φ, hφ, h0⟩ := exists_linearMap_residue _ hN
    obtain ⟨D, rfl⟩ := (h m hm).2 φ
    have : D = 0 := LinearMap.ext fun x => by
      have h1 : D (π (s x)) = 0 := h0 _ ⟨x, rfl⟩
      have h2 : π (s x) = x := LinearMap.congr_fun hs' x
      rwa [h2] at h1
    exact hφ (by simp [this])
  refine ⟨fun x y hxy => ?_, hs⟩
  obtain ⟨x, rfl⟩ := hss x
  obtain ⟨y, rfl⟩ := hss y
  have h1 : π (s x) = x := LinearMap.congr_fun hs' x
  have h2 : π (s y) = y := LinearMap.congr_fun hs' y
  rw [h1, h2] at hxy
  rw [hxy]

theorem formallyEtale_of_mapBaseChange {S P A : Type} [CommRing S] [CommRing P] [CommRing A] [Algebra S P] [Algebra S A]
    [Algebra P A] [IsScalarTower S P A] [Algebra.FormallySmooth S A] (h : Function.Bijective (mapBaseChange S P A)) :
    Algebra.FormallyEtale P A := by
  refine ⟨subsingleton_of_forall_eq 0 fun x => ?_, subsingleton_of_forall_eq 0 fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective S P A x
    exact (exact_mapBaseChange_map S P A y).mpr (h.2 y)
  · have h1 : Algebra.H1Cotangent.δ S P A x = 0 :=
      h.1 (((Algebra.H1Cotangent.exact_δ_mapBaseChange S P A _).mpr ⟨x, rfl⟩).trans (map_zero _).symm)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ S P A x).mp h1
    rw [Subsingleton.elim y 0, map_zero]

theorem lJacobi_of : LJacobi := by
  intro S A κ _ _ _ _ _ t h
  let : Algebra (MvPolynomial κ S) A := (aeval (R := S) t).toRingHom.toAlgebra
  have : IsScalarTower S (MvPolynomial κ S) A := .of_algebraMap_eq fun x => ((aeval (R := S) t).commutes x).symm
  have ht (k : κ) : algebraMap (MvPolynomial κ S) A (X k) = t k := aeval_X t k
  let b := (mvPolynomialBasis S κ).baseChange A
  have hb (k : κ) : mapBaseChange S (MvPolynomial κ S) A (b k) = D S A (t k) := by
    simp [b, mapBaseChange_tmul, map_D, ht]
  have := Module.Finite.of_basis b
  refine ⟨formallyEtale_of_mapBaseChange (S := S) (bijective_of_residue _ fun m hm => ?_),
    .of_restrict_scalars_finitePresentation S _ A⟩
  let := Ideal.Quotient.field m
  have h' := h (A ⧸ m)
  refine ⟨fun D₁ D₂ h12 => (linearMapEquivDerivation S A).injective (h'.1 (funext fun k => ?_)), fun φ => ?_⟩
  · have := LinearMap.congr_fun h12 (b k)
    simp only [LinearMap.comp_apply, hb] at this
    exact this
  · obtain ⟨D₁, hD⟩ := h'.2 fun k => φ (b k)
    refine ⟨D₁.liftKaehlerDifferential, b.ext fun k => ?_⟩
    simp only [LinearMap.comp_apply, hb, Derivation.liftKaehlerDifferential_comp_D]
    exact congrFun hD k

end AbelianMotives.ClassicalResults₂.Cv
