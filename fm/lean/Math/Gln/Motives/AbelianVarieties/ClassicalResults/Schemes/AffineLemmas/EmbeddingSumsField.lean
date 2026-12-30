import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω] [FiniteDimensional F E] [IsAlgClosed Ω]

theorem lConn_bijective {D : ℕ} (σ : Fin D → E →ₐ[F] Ω) (hσ : Function.Injective σ) (hD : Module.finrank F E ≤ D) :
    Algebra.IsSeparable F E ∧ Function.Bijective σ := by
  have h1 := Field.finSepDegree_eq_of_isAlgClosed F E Ω
  have h2 := Field.finSepDegree_le_finrank F E
  have h3 : D ≤ Nat.card (E →ₐ[F] Ω) := by simpa using Nat.card_le_card_of_injective σ hσ
  refine ⟨(Field.finSepDegree_eq_finrank_iff F E).1 (by omega), ?_⟩
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨hσ, by simp only [Nat.card_eq_fintype_card (α := Fin D), Fintype.card_fin]; omega⟩

theorem lConn_sum_integral {P : Type} [CommRing P] [Algebra P F] [Algebra P E] [IsScalarTower P F E]
    [Algebra.IsSeparable F E] (z : E) (hz : IsIntegral P z) :
    ∃ c : F, IsIntegral P c ∧ algebraMap F Ω c = ∑ σ : E →ₐ[F] Ω, σ z :=
  ⟨Algebra.trace F E z, Algebra.isIntegral_trace hz, trace_eq_sum_embeddings Ω⟩

theorem lConn_empty_or_univ [Algebra.IsSeparable F E] (I : Finset (E →ₐ[F] Ω))
    (h : ∀ z, ∃ c : F, algebraMap F Ω c = ∑ σ ∈ I, σ z) : (∀ σ, σ ∉ I) ∨ ∀ σ, σ ∈ I := by
  classical
  choose T hT using h
  have hinj := (algebraMap F Ω).injective
  let T' : E →ₗ[F] F :=
    { toFun := T
      map_add' := fun a b => hinj (by simp only [map_add, hT, Finset.sum_add_distrib])
      map_smul' := fun c a => hinj (by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, hT, Algebra.smul_def, Finset.mul_sum, AlgHom.commutes]) }
  obtain ⟨w, hw⟩ := ((Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)).surjective T'
  have hw' (z : E) : ∑ σ : E →ₐ[F] Ω, σ w * σ z = ∑ σ ∈ I, σ z := by
    have h1 : Algebra.trace F E (w * z) = T z := LinearMap.congr_fun hw z
    rw [← hT, ← h1, trace_eq_sum_embeddings Ω]
    simp only [map_mul]
  have hli := Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap F E Ω)
    (fun σ => σ w - if σ ∈ I then 1 else 0) (by
      ext z
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, hw', ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, sub_self,
        LinearMap.zero_apply])
  by_cases hw0 : w = 0
  · refine Or.inl fun σ hσ => ?_
    simpa [hw0, hσ] using hli σ
  · refine Or.inr fun σ => by_contra fun hσ => ?_
    simpa [hw0, hσ] using hli σ

end AbelianMotives.ClassicalResults₂.Cv
