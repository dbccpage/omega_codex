import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.AlgebraicSections

noncomputable section
namespace SteinbergForms.Abelian
open Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois

theorem isAlgebraic_subfield (K : Subfield Qbar) : Algebra.IsAlgebraic K Qbar :=
  have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
  .tower_top (K := ℚ) K

theorem mem_closure_of_fixed {s : Set Qbar} {x} (h : ∀ σ : Qbar →+* Qbar, (∀ y ∈ s, σ y = y) → σ x = x) : x ∈ Subfield.closure s := by
  have : IsAlgClosure (Subfield.closure s) Qbar := ⟨inferInstance, isAlgebraic_subfield _⟩
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Subfield.closure s) x).2 fun σ => h σ fun y m => σ.commutes ⟨y, Subfield.subset_closure m⟩
  exact y.2

instance : Countable Qbar := Set.countable_univ_iff.1 <| (@Algebraic.countable ℚ Qbar _ _ _ _ (AlgebraicClosure.instAlgebra ℚ) _ _).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x

theorem exists_equiv {K : Type} [Field K] [Algebra K ℂ] {s : Set ℂ} (h : IsTranscendenceBasis K ((↑) : s → ℂ)) (e : MvPolynomial s K ≃+* MvPolynomial s K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p, τ (p.aeval (↑)) = (e p).aeval (↑) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  let u := h.1.aevalEquiv.toRingEquiv
  exact ⟨_, fun p => (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ (u.symm.trans (e.trans u)) (u p)).trans (by simp; rfl)⟩

theorem exists_extension (σ : Qbar →+* Qbar) : ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (toC x) = toC (σ x) := by
  have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
  have b := Algebra.IsAlgebraic.algHom_bijective σ.toRatAlgHom
  let := toC.toAlgebra
  obtain ⟨s, h⟩ := exists_isTranscendenceBasis Qbar ℂ
  obtain ⟨τ, e⟩ := exists_equiv h (MvPolynomial.mapEquiv s (.ofBijective σ b))
  exact ⟨τ, fun x => by simpa using! e (.C x)⟩

theorem mem_range_of_countable {S : Set ℂ} (c : S.Countable) {z} (h : ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (toC x) = toC x) → τ z ∈ S) : z ∈ toC.fieldRange := by
  classical
  let := toC.toAlgebra
  by_contra n
  obtain ⟨s, l, b⟩ := exists_isTranscendenceBasis_superset (R := Qbar) (s := {z}) <| algebraicIndependent_unique_type_iff.2 fun a =>
    n (minpoly.mem_range_of_degree_eq_one Qbar z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral)))
  have : Countable s := c.mono (s₁ := s) fun y m => by
    obtain ⟨τ, e⟩ := exists_equiv b (MvPolynomial.renameEquiv Qbar (.swap ⟨z, l rfl⟩ ⟨y, m⟩)).toRingEquiv
    convert h τ fun x => by simpa using! e (.C x)
    simpa using (e (.X ⟨z, l rfl⟩)).symm
  have : Countable (MvPolynomial s Qbar) := (MvPolynomial.basisMonomials s Qbar).repr.injective.countable
  have := b.1.aevalEquiv.surjective.countable
  exact not_countable_complex ((Algebraic.countable (Algebra.adjoin Qbar (Set.range ((↑) : s → ℂ))) ℂ).mono fun x _ => b.isAlgebraic.1 x)

end Galois
end SteinbergForms.Abelian
