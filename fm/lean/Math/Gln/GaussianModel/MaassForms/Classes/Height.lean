import Gln.GaussianModel.MaassForms.Classes.HilbertFunction
import Gln.GaussianModel.MaassForms.Classes.Product.Basic
import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.MaassForms.Variety.Defs

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type}

structure Height.IsVar {k F : SubField Ω} {C : AnyCurve Ω} (h : Height k F) (v : C.out.Var) : Prop where
  surjective {κ : Type} [Finite κ] (Y : h.L.Sub κ) : ∃ X, F X ∧ h.emb X = Y
  bdl_iff {κ : Type} [Finite κ] {X : Ω.Sub κ} : F X → (Bdl (h.emb X) ↔ v.Subbundle₃ X)
  ht_eq {κ : Type} [Finite κ] {X : Ω.Sub κ} : F X → ht (h.emb X) = v.ht X
  h0_eq {κ : Type} [Finite κ] {X : Ω.Sub κ} : v.Subbundle₃ X → GaussianFoundations.h0 ⊥ (h.emb X) = v.h0 X

namespace Product
variable (V : Product Ω ι)

theorem exists_height (i : ι) : ∃ h : Height V.const V.field, h.IsVar (V.var i) := by
  have := (V.curve i).rich
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := (V.var i).exists_small
  have r : V.field = s.ext.emb.range := by rw [s.range_eq, var_field]
  have e {κ : Type} [Finite κ] {X : Ω.Sub κ} (x : V.field X) : ∃ Y, s.ext.emb Y = X := SitedFieldEmbedding.range_apply _ |>.1 (r ▸ x)
  refine ⟨{ L, emb := s.ext.emb.invOn.restrict r.le, le := V.const_le, neutral := fun c => ?_ }, fun Y => ⟨s.ext.emb Y, by simp [r], by simp⟩,
    fun x => ?_, fun x => ?_, fun b => ?_⟩
  · obtain ⟨Y, rfl⟩ := e (V.const_le c)
    simpa [s.world.neutral_iff, s.const_eq] using V.const_le_fieldOn _ c
  · obtain ⟨Y, rfl⟩ := e x; simp [s.bdl_iff]
  · obtain ⟨Y, rfl⟩ := e x; simp [s.ht_eq]
  · obtain ⟨Y, rfl⟩ := e (V.var_field i ▸ b.1); simp [s.h0_eq, s.world.h0_eq (s.bdl_iff.1 b)]

@[irreducible] def height (i : ι) : Height V.const V.field := (V.exists_height i).choose

theorem isVar (i : ι) : (V.height i).IsVar (V.var i) := by rw [height]; exact (V.exists_height i).choose_spec

end Product
end Maass
