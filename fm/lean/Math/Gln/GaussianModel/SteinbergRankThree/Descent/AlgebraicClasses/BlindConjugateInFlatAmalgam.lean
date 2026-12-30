import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms.Algebraicity₂ RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality RankTwoForms.Surf Filter
open scoped RealInnerProductSpace

theorem blind_exists_flat_pair_inner_eq_zero {K N C M : RankTwoForms.Ground} (j : K.Hom N) (d : K.Hom C) (τ : C.Hom M) (flat : FlatExt j.emb) (cl : SeparablyClosed C.k) :
    ∃ p : Pair j (τ.comp d), FlatExt p.right.emb ∧ ∀ Δ, IsTrue Δ → (∀ V, ⟪τ.prim V, Δ⟫ = 0) → ∀ V, p.inner V Δ = 0 := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨I, 𝒰, _, ⟨e⟩⟩ := Remote.exists_imitation flat c r
  obtain ⟨a, comm, -⟩ := e.exists_fEmb
  let A := (MatrixExtension.map (d.emb.upow 𝒰)).comp a
  let B : Mod j ((C.diag 𝒰).comp d) := ⟨A, SitedFieldEmbedding.ext fun _ _ X => (congrArg (MatrixExtension.map (d.emb.upow 𝒰) ·) (fEmb_congr comm X)).trans (by simp),
    fun X g => by simpa only [A.map_perm] using exists_swap (A X) g⟩
  obtain ⟨t, s⟩ : (B.law (τ.upow 𝒰)).support.Nonempty := (exists_support (μ := B.law (τ.upow 𝒰)) isClosed_univ (by simp)).imp fun _ h => h.1
  obtain ⟨p, rfl, gen, -⟩ := B.exists_pair s
  have square : (τ.upow 𝒰).comp ((C.diag 𝒰).comp d) = (M.diag 𝒰).comp (τ.comp d) := RankTwoForms.Ground.Hom.ext (SitedFieldEmbedding.ext fun _ _ X => by simp)
  refine ⟨⟨p.Ω, p.left, p.right.comp (M.diag 𝒰), p.comm.trans (congrArg p.right.comp square)⟩, (flatExt_udiag _ 𝒰).trans ?_, fun Δ t orth V => ?_⟩
  · exact Flat.generated (σ := .id _) (B := .ofEmb p.left.emb.toEmb)
      (.of_mem fun _ c o => support_flat IsRich.out (FlatExt.refl _).flatExt_scalar_comp c (by simpa using o) (isModule B.emb _) s)
      fun _ _ => by rw [Family.field_ofEmb]; exact gen.ge trivial
  rw [Pair.inner, RankTwoForms.Ground.Hom.prim_comp]
  refine B.inner_eq_zero_of_type_mem_support (D := 0) (separablyClosed_ultrapower 𝒰 cl) ?_ ?_ s V
  · rw [map_zero, add_zero]
    exact t.imp fun a n => ⟨(M.diag 𝒰).change.nef n.1, map_neg (M.diag 𝒰).prim Δ ▸ (M.diag 𝒰).change.nef n.2⟩
  exact Gauss.blind_inner_eq_zero_ultraproduct (g := τ) (D := 0) (Δ := Δ) (by simpa) 𝒰 (i := fun _ => C.id) (fun _ => ⟨M, τ, M.id, rfl⟩)
    (fun _ V => (congrArg (⟪τ.prim V, ·⟫) (M.id.change.prim_id _)).trans (orth V)) (C.diag 𝒰).change (τ.upow 𝒰).change (M.diag 𝒰).change

end SteinbergRankThree.Descent
