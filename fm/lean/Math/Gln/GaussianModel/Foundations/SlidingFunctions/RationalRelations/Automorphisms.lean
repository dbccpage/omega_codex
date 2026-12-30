import Mathlib

namespace GaussianFoundations.SlidingFunctions.Relations

theorem exists_extension (F : Subfield ℂ) (e : F ≃+* F) : ∃ τ : ℂ ≃+* ℂ, ∀ x : F, τ x = e x := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis F ℂ
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ b
  let a := b.1.aevalEquiv
  let f := a.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s e).trans a.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f, fun x => (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f (algebraMap F _ x)).trans ?_⟩
  have : f (algebraMap F _ x) = algebraMap F _ (e x) := by simp [f, ← a.commutes (e x)]
  rw [this]; rfl

theorem exists_automorphism {E : Subfield ℂ} [Algebra.IsAlgebraic ℚ E] (φ : E →+* ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ x : E, τ x = φ x := by
  let A := algebraicClosure ℚ ℂ
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure ℚ ℂ).1
  let r (ψ : E →+* ℂ) : E →+* A := ψ.codRestrict A fun x => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom ψ.toRatAlgHom)
  let _ := (r E.subtype).toAlgebra
  have : Algebra.IsAlgebraic E A := .tower_top (K := ℚ) E
  obtain ⟨g, h⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (E := A) (r φ).toRatAlgHom
  obtain ⟨τ, t⟩ := exists_extension A.toSubfield (.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g))
  exact ⟨τ, fun x => (t (r E.subtype x)).trans congr(($h x).1)⟩

theorem exists_automorphism_root {z z' : ℂ} (h : z' ∈ (minpoly ℚ z).aroots ℂ) : ∃ τ : ℂ ≃+* ℂ, τ z = z' := by
  have i : IsIntegral ℚ z := by by_contra n; simp [minpoly.eq_zero n] at h
  let E := IntermediateField.adjoin ℚ {z}
  have : Algebra.IsAlgebraic ℚ E.toSubfield := IntermediateField.isAlgebraic_adjoin_simple i
  obtain ⟨τ, t⟩ := exists_automorphism (E := E.toSubfield) ((IntermediateField.algHomAdjoinIntegralEquiv ℚ i).symm ⟨z', h⟩).toRingHom
  exact ⟨τ, (t (IntermediateField.AdjoinSimple.gen ℚ z)).trans (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ i _)⟩

end GaussianFoundations.SlidingFunctions.Relations
