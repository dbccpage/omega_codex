import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.AllFields.WeightFiltration.OperatorMatrices
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients

set_option autoImplicit false

open NumberField Matrix FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

theorem isDeRham_of {K : Type} [Field K] [NumberField K] {ℓ n r : ℕ} [Fact ℓ.Prime]
    {τ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (PadicAlgCl ℓ)} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : PureGeometricRepresentations.IsImage τ ρ) (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E] (mem : ∀ g i j, (τ g).val i j ∈ E)
    (dr : FontaineMazurTheory.IsDeRham ρ) : FontaineMazurTheory.IsDeRham τ := by
  have k := h.coefficientsIn dr.coefficientsIn
  refine (isDeRham_iff τ).2 fun e => ?_
  let φ : (localField e).fixingSubgroup →* Gal(AlgebraicClosure K/K) := .mk' (restrict e) fun a b =>
    AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, restrict_spec, restrict_spec, restrict_spec]; rfl)
  have : IsDomain (PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) := PeriodRingTheory.isDomain_deRhamPlus (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  exact FontaineMazurTheory.Automorphy.CMFields.span_of_entries (B := FontaineMazurTheory.DeRhamPeriods ℓ) (α := FontaineMazurTheory.DeRham.Kummer.action ℓ)
    (H := (localField e).fixingSubgroup) ((Units.coeHom _).comp (τ.comp φ)) E (fun g => mem _) fun ψ v =>
      (k e ψ v).imp fun f hf => ⟨hf.1, fun g => hf.2 g.1 _ (restrict_spec e g)⟩

theorem under : St_Under := fun k _ ℓ _ A B r s τ ρ c sq hτ hρ dr => by
  have h : PureGeometricRepresentations.IsImage (τ.comp c.autCongr.symm.toMonoidHom) (ρ.comp c.autCongr.symm.toMonoidHom) :=
    (Gr.isImage sq hρ hτ).imp fun L hL g => hL _
  obtain ⟨b, hb⟩ := hτ
  refine isDeRham_of h ⊥ (fun g i j => ?_) dr
  rw [MonoidHom.comp_apply, hb]
  exact IntermediateField.algebraMap_mem _ _

end MainClauses.ArithmeticGeometry.Mixed.Dr
