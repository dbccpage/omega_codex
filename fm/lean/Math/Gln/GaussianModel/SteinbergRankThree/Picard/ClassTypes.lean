import Gln.GaussianModel.SteinbergRankThree.Picard.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFieldExtensions

noncomputable section

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms Finsupp

variable [Datum] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗] {v : 𝔾 → 𝓗} {A A' : Base 𝔾}

theorem OfType.map {y} (h : A.OfType v y) (f : A.SurfaceClass →L[ℝ] A'.SurfaceClass) (e : ∀ g y, f (A.act g y) = A'.act g (f y)) : A'.OfType v (f y) :=
  have ⟨C, l⟩ := h
  ⟨‖f‖ * C, fun c => by grw [mul_assoc, ← l c, ← f.le_opNorm]; simp [linearCombination_apply, map_finsuppSum, e]⟩

variable (A v) in
def ofType : Submodule ℝ A.SurfaceClass where
  carrier := {y | A.OfType v y}
  zero_mem' := ⟨0, by simp [linearCombination_apply]⟩
  add_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C', fun c => by grw [add_mul, ← h c, ← k c, ← norm_add_le]; simp [linearCombination_apply]⟩
  smul_mem' t y := fun ⟨C, h⟩ => ⟨‖t‖ * C, fun c => by
    grw [mul_assoc, ← h c, ← norm_smul]; simp [linearCombination_apply, Finsupp.smul_sum, smul_comm t]⟩

variable (A v) in
def kind : A.Kind where
  space B := B.trueClasses ⊓ B.ofType v
  isTrue m := m.1
  cl_mem f _ m := ⟨f.isTrue m.1, OfType.map m.2 _ f.cl_act⟩
  proj_mem f _ m := ⟨f.isTrue_proj m.1, OfType.map m.2 _ f.proj_act⟩

theorem mem_kind {B : A.Over} {y} : y ∈ (A.kind v).space B ↔ B.IsTrue y ∧ B.OfType v y := .rfl

namespace Over.Adic
variable {K : Lin} [Tensor K] [ValuedField K] {ξ : SitedFieldEmbedding A.k K} {B C : A.Over}

theorem of_hom (h : C.Adic ξ) (f : B.Hom C) : B.Adic ξ :=
  have ⟨F, _, a, b, j, i, h, e⟩ := h; ⟨F, _, a, b, j, i.comp f.emb, h, by rw [← e, ← f.comm]; rfl⟩

theorem flat (h : B.Adic ξ) (f : B.Hom C) (flat : FlatExt f.emb) : C.Adic ξ := by
  obtain ⟨F, _, _, _, j, i, h, e⟩ := h
  obtain ⟨E, _, a, b, l, r, c, flat⟩ := exists_amalgam flat i
  exact ⟨E, _, a, b, _, l, h.flat flat, f.comm ▸ congr(($c).comp B.base).trans congr(r.comp $e)⟩

end Over.Adic

end SteinbergRankThree.Descent.Base
