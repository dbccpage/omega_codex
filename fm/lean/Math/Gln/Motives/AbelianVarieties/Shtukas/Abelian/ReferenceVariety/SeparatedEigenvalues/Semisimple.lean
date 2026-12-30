import Gln.Motives.AbelianVarieties.Weights.SatoTate.BaseChange
import Gln.Motives.AbelianVarieties.Weights.Examples.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Separated
open Module Matrix Weights.SatoTate Weights.Examples
variable {k L Γ : Type} [Field k] [CharZero k] [Field L] [Group Γ] {d : ℕ} {ρ : Γ →* Matrix (Fin d) (Fin d) k}
  (ss : IsSemisimpleRing (Algebra.adjoin k (Set.range ρ)))
include ss

theorem nondeg {x} (hx : x ∈ Algebra.adjoin k (Set.range ρ)) (h : ∀ σ, (ρ σ * x).trace = 0) : x = 0 := by
  have tr (y) (hy : y ∈ Algebra.adjoin k (Set.range ρ)) : (y * x).trace = 0 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨σ, rfl⟩ := hy; exact h σ
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, ha, hb]
    | smul c a _ ha => simp [ha]
  obtain ⟨e, idem, he⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨x, hx⟩ : Algebra.adjoin k (Set.range ρ))})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (he.ge (Ideal.mem_span_singleton_self e))
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (he.le (Ideal.mem_span_singleton_self _))
  have i : IsIdempotentElem e.1.toLin' := by rw [IsIdempotentElem, End.mul_eq_comp, ← toLin'_mul]; exact congrArg (·.1.toLin') idem
  have e0 : e.1 = 0 := toLin'.map_eq_zero_iff.1 (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero i (by
    rw [trace_toLin'_eq, ← hy]; exact tr y y.2))
  exact (congrArg Subtype.val hz).symm.trans (mul_eq_zero_of_right z.1 e0)

theorem semisimple_map (j : k →+* L) : (ofMatrix (j.mapMatrix.toMonoidHom.comp ρ)).IsSemisimpleRepresentation := by
  set π := ofMatrix (j.mapMatrix.toMonoidHom.comp ρ)
  suffices h : _ from ⟨fun W => by
    obtain ⟨W', h1, h2⟩ := complement_of_nondeg (ρ := π) h W.toSubmodule fun σ _ hw => W.apply_mem_toSubmodule σ hw
    exact ⟨⟨W', fun σ w hw => h1 σ w hw⟩, .of_eq (Subrepresentation.toSubmodule_injective h2.inf_eq_bot)
      (Subrepresentation.toSubmodule_injective h2.sup_eq_top)⟩⟩
  have hπ (σ) : (π σ).toMatrix' = (ρ σ).map j := LinearMap.toMatrix'_toLin' _
  have tr (x y : End L (Fin d → L)) : LinearMap.trace L _ (x * y) = ∑ i, ∑ l, x.toMatrix' i l * y.toMatrix' l i := by
    rw [LinearMap.trace_eq_matrix_trace L (Pi.basisFun L (Fin d)), LinearMap.toMatrix_mul]; rfl
  refine fun a ha => LinearMap.toMatrix'.injective ?_
  let _ := j.toAlgebra
  rw [map_zero]
  refine Matrix.ext fun i l => (forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  have hφ (c x) : φ (j c * x) = c * φ x := φ.map_smul c x
  have hb : (π.asAlgebraHom a).toMatrix'.map φ ∈ Algebra.adjoin k (Set.range ρ) := by
    clear ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa only [map_add, Matrix.map_add _ φ.map_add] using add_mem ha hb
    | single g c =>
      convert Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := k) (Set.mem_range_self (f := ρ) g)) (φ c)
      ext i l
      simp only [Representation.asAlgebraHom_single, map_smul, hπ, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [mul_comm c, hφ, mul_comm]
  refine congrFun₂ (nondeg ss hb fun σ => ?_) i l
  simpa only [tr, hπ, map_sum, Matrix.map_apply, hφ, map_zero, Matrix.trace, diag, Matrix.mul_apply] using congrArg φ (ha σ)

end ShtukaTheory.Abelian.Reference.Separated
