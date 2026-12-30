import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Steps
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Traces
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Reformulation
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice

set_option autoImplicit false

open NumberField Matrix FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.DualFunctionalEquation

theorem dual_val_eq {G E : Type} [Group G] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) (g : G) : (dual τ g).val = (τ g⁻¹).valᵀ := by
  rw [map_inv]
  rfl

theorem transpose_mulVec_eq {E : Type} [Field E] {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (v : Fin n → E) :
    Mᵀ *ᵥ v = ∑ a, ∑ b, (M *ᵥ Pi.single b 1) a • (Pi.single b (v a) : Fin n → E) := by
  funext i
  simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

variable {K : Type} [Field K] [NumberField K] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}

omit [NumberField K] in
theorem coefficientsIn_dual (k : FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) :
    FontaineMazurTheory.DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (dual ρ) := fun e φ v => by
  choose f mem eq using fun a b : Fin r => k e
    (φ.comp (((LinearMap.proj a : (Fin r → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ).smulRight
      (Pi.single b (v a) : Fin r → PadicAlgCl ℓ)).restrictScalars ℚ_[ℓ])) (Pi.single b 1)
  refine ⟨∑ a, ∑ b, fun g => FontaineMazurTheory.DeRham.Kummer.action ℓ g⁻¹ (f a b g⁻¹),
    sum_mem fun a _ => sum_mem fun b _ => FontaineMazurTheory.DeRham.Kummer.inv_mem_admissible (mem a b), fun g s comm => ?_⟩
  have comm' (x : AlgebraicClosure K) : e (s⁻¹ x) = g⁻¹ (e x) :=
    (AlgEquiv.eq_symm_apply g).2 ((comm _).symm.trans (congrArg e (s.apply_symm_apply x)))
  rw [dual_val_eq, transpose_mulVec_eq]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← eq a b g⁻¹ s⁻¹ comm', AlgEquiv.commutes]
  rfl

theorem isDeRham_dual (geo : Geometric ρ) : FontaineMazurTheory.IsDeRham (dual ρ) := by
  have k := coefficientsIn_dual ((geometric_iff ρ).1 geo).2.2.coefficientsIn
  obtain ⟨-, -, E, _, _, _, j, ρ₀, eq, -⟩ := geo
  have : FiniteDimensional ℚ_[ℓ] j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  have mem (g : Gal(AlgebraicClosure K/K)) (a b : Fin r) : (dual ρ g).val a b ∈ j.fieldRange := by
    rw [dual_val_eq]
    exact ⟨(ρ₀ g⁻¹).val b a, by rw [eq]; rfl⟩
  generalize dual ρ = τ at k mem
  refine (isDeRham_iff τ).2 fun e => ?_
  let φ : (localField e).fixingSubgroup →* Gal(AlgebraicClosure K/K) := .mk' (restrict e) fun a b =>
    AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, restrict_spec, restrict_spec, restrict_spec]; rfl)
  have : IsDomain (PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) := PeriodRingTheory.isDomain_deRhamPlus (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ])
  exact FontaineMazurTheory.Automorphy.CMFields.span_of_entries (B := FontaineMazurTheory.DeRhamPeriods ℓ) (α := FontaineMazurTheory.DeRham.Kummer.action ℓ)
    (H := (localField e).fixingSubgroup) ((Units.coeHom _).comp (τ.comp φ)) j.fieldRange (fun g => mem _) fun ψ v =>
      (k e ψ v).imp fun f hf => ⟨hf.1, fun g => hf.2 g.1 _ (restrict_spec e g)⟩

theorem st_geometric : St_geometric := fun F _ ℓ _ r ρ geo => by
  have val : Continuous fun g => (dual ρ g).val := by
    rw [funext (dual_val_eq ρ)]
    exact (Units.continuous_val.comp (geo.1.comp continuous_inv)).matrix_transpose
  refine ⟨Units.continuous_iff.2 ⟨val, ?_⟩, geo.2.subset fun 𝔭 ⟨𝔓, a, b, g, c, ne⟩ => ⟨𝔓, a, b, g, c, fun one => ne ?_⟩,
    isDeRham_dual ((geometric_iff _).2 ⟨geo.1, geo.2, geo.3⟩)⟩
  · simp only [← map_inv]
    exact val.comp continuous_inv
  · exact (congrArg (inverseTranspose _ r) one).trans (map_one _)

end MainClauses.ArithmeticGeometry.DualFunctionalEquation
