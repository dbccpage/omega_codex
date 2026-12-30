import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb)
open Model

theorem chart_trans {k : Fld} {F : Type} [Field F] {σ : k ≃+* F} {θ} (i : Qb ≃ₐ[k] AlgebraicClosure k) : IsTransport σ θ → Field.IsChart σ (i.autCongr.trans θ) :=
  fun ⟨J, h, e⟩ => ⟨i.toRingEquiv.trans J, fun a => (congrArg J (i.commutes a)).trans (h a), fun g z => (e _ _).trans (congrArg (fun y => J (i (g y))) (i.symm_apply_apply z))⟩

theorem st_gal : St_gal := by
  intro k _ F _ _ σ θ n r ψ A T has
  have key (i a t) (h : LocalLanglandsTheory.IsArtin t) (e : ∀ g, t g = (a * r (θ (Formal.transport i g)) * a⁻¹).val) : ψ.Gal r ↔ Artin.Corresponds h A := by
    obtain ⟨J, o, c⟩ := chart_trans i T
    have hj (x : k) : J.symm (algebraMap F _ (σ x)) = x := J.symm_apply_eq.2 (o x).symm
    have f (g) : (MulAut.conj a).toMonoidHom.comp r g * a = a * r g := inv_mul_cancel_right _ _
    refine .trans ⟨gal_conj (conj_symm f), gal_conj f⟩ (((s_galois inputs (s_forms inputs) k F σ n).2 t h).2 J.symm _ ψ A ((galM_iff hj).2 fun g => ?_) has)
    refine (e _).trans (congrArg (fun u => (a * r u * a⁻¹).val) (AlgEquiv.ext (J.surjective.forall.2 fun z => (c _ z).trans (J.symm_apply_eq.1 ?_).symm)))
    rw [galEquiv_apply hj, J.symm_apply_apply]
    rfl
  refine ⟨fun ⟨c, y⟩ => ?_, fun c => ⟨(c.continuous.comp T.symm.continuous).congr fun g => congrArg r (θ.apply_symm_apply g), ?_⟩⟩
  · obtain ⟨i⟩ := Formal.nonempty_move k
    obtain ⟨-, t, h, a, e, -⟩ := Formal.exists_form (ρ := r.comp θ.toMonoidHom) i Formal.inputs (c.comp T.continuous)
    exact ⟨t, h, ⟨i, a, e⟩, (key i a t h e).1 y⟩
  · obtain ⟨t, h, ⟨i, a, e⟩, d⟩ := c
    exact (key i a t h e).2 d

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
