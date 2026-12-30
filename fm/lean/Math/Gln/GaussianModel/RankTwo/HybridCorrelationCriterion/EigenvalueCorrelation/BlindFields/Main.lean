import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Flags
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.Ultraproduct

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois Maass GaussianFoundations.Flag Set Filter Topology Algebraicity₂ Algebraicity₂.DeFinettiTheory Surf
open GaussianFoundations.Nullstellensatz hiding Terms
open scoped RealInnerProductSpace

theorem exists_room {S : Set Site} (s : S.Countable) : ∃ P : Spins, S ⊆ P.sites {0} ∧
    ∀ {F Ω M : Lin} [Tensor F] [Tensor Ω] [Complete Ω] [Tensor M] [Complete M] {j : SitedFieldEmbedding F Ω} {i : SitedFieldEmbedding F M} {G Y}, On S Y →
      (∃ x, Single j i G Y x) → ∃ x, Single j i G Y x ∧ ∀ t, On (P.sites {0}) (x t) := by
  obtain ⟨R, r, n⟩ := exists_infinite_sites
  obtain ⟨k, d⟩ := Site.exists_disjoint r s
  obtain ⟨P, e, -⟩ := exists_spins (s.union (r.image k)) countable_empty
  refine ⟨P, e ▸ subset_union_left, fun {F Ω M _ _ _ _ _ j i G Y} o ⟨x, h⟩ => ?_⟩
  obtain ⟨T, t, q⟩ := exists_sites ![x]
  obtain ⟨g, f, l⟩ := Remote.exists_perm_into s (t.mono sdiff_subset) (n.image k.injective.injOn) disjoint_sdiff_right d
  refine ⟨img (perm g) x, ⟨fun t => G.perm_mem g (h.mem t), ((Map.isEmb_ofEmb _).mean _).trans h.mean, fun s t l => ?_, ?_⟩,
    fun t => On.mono (On.image (q 0 t) g) (by rw [e]; clear * - f l; grind)⟩
  · obtain k | k := h.varies s t l <;> simp [k]
  · simpa only [On.fixed o f] using h.passes.perm g

theorem single_uprod {I : Type} {𝒰 : Ultrafilter I} {F Ω M : I → Lin} [∀ n, Tensor (F n)] [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (M n)] [∀ n, Complete (M n)]
    {j : ∀ n, SitedFieldEmbedding (F n) (Ω n)} {i : ∀ n, SitedFieldEmbedding (F n) (M n)} {G : ∀ n, SubField (M n)} {H : ∀ n, SubField (Ω n)} (h : ∀ n Y, H n Y → ∃ x, Single (j n) (i n) (G n) Y x) {Y} :
    SubField.uprod 𝒰 H Y → ∃ x, Single (.uprod 𝒰 j) (.uprod 𝒰 i) (.uprod 𝒰 G) Y x := by
  rintro ⟨Y, lim, m, rfl⟩
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨P, l, room⟩ := exists_room s
  choose x h q using fun n => room (o n) (h n _ (m n))
  replace o n := On.mono (o n) l
  obtain ⟨y, k⟩ := exists_limit (G := G) (.of_forall fun n t => ⟨q n t, (h n).mem t⟩) (fun r l => .of_forall fun n s t _ => (h n).varies s t (by linarith))
    ((tendsto_rk_ultralimit 𝒰 Y).congr fun n => (h n).mean.symm)
  refine ⟨y, k (on_ultralimit (.of_forall o)) rfl fun d Z => ?_⟩
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
  refine ⟨fun n => i n (Z n), _, inferInstance, by simp, ?_, .of_forall fun n => (h n).below (o n) (q n) d (Z n)⟩
  rw [SitedFieldEmbedding.uprod_ultralimit]
  refine SitedUltraproduct.FlagLim.meanOn ?_ HasLim.out
  induction d with
  | zero => exact SitedUltraproduct.flagLim_const _ 0
  | succ d ih => exact ih.add ((SitedUltraproduct.flagLim_ind _ lim.out).perm _)

theorem exists_projection [Projections] {K F : Ground} (e : K.Hom F) {D} (t : IsTrue D) : ∃ E, IsTrue E ∧ ∀ V, ⟪e.prim V, D⟫ = ⟪V, E⟫ := by
  have : CompleteSpace e.prim.toLinearMap.range := e.prim.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  obtain ⟨_, ⟨E, rfl⟩, h⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := e.prim.toLinearMap.range) D
  replace h V : ⟪e.prim V, D⟫ = ⟪V, E⟫ := by simpa [inner_sub_right, sub_eq_zero] using h _ ⟨V, rfl⟩
  exact ⟨E, t.imp fun _ => .imp (Projections.out e (by simp [inner_sub_right, h])) (Projections.out e (by simp [inner_add_right, h])), h⟩

instance [Terms] [Orthogonal] [Projections] : Algebraic where
  out {Ω _ _ S I} 𝒰 _ T P η mass strong copies t := by
    let e := umap 𝒰 fun i => (T i).j.comp (T i).e; let τ := (umap 𝒰 fun i => (T i).τ).ground
    let Q : Residue e.ground := ⟨_, _, (umap 𝒰 fun i => (P i).ν).ground, (umap 𝒰 fun i => (P i).near).ground, (umap 𝒰 fun i => (P i).far).ground,
      Ground.Hom.ext <| by simpa [e, ← SitedFieldEmbedding.uprod_comp] using! congrArg (SitedFieldEmbedding.uprod 𝒰) (funext fun i => congrArg Descent.Coeff.Hom.emb (P i).comm)⟩
    obtain ⟨D, a, far⟩ := exists_projection Q.far (isTrue_prim t Q.near)
    obtain ⟨v, b, alg⟩ := exists_projection τ a
    have tr : IsTrue (D - τ.prim v) := by
      obtain ⟨x, a, a'⟩ := a; obtain ⟨y, b, b'⟩ := isTrue_prim b τ
      exact ⟨x + y, by simpa [sub_eq_add_neg] using a.add b', by simpa [neg_add_eq_sub] using a'.add b⟩
    have orth V : ⟪τ.prim V, D - τ.prim v⟫ = 0 := by simp [inner_sub_right, alg]
    choose B lim single using fun i => exists_all (e := (T i).e.ground) (j := (T i).j.ground) (T i).gal
      (Q := ⟨_, _, (P i).ν.ground, (P i).near.ground, (P i).far.ground, congrArg Descent.Coeff.Hom.ground (P i).comm⟩) (P i).averaged
    have zero := Orthogonal.out ⟨Ω, S, mass, _, S.surf.isChange _⟩ Q strong copies tr ⟨⟨_, _, _, _, _, (ultraproductPair 𝒰 (e := fun i => (T i).j.comp (T i).e) fun i => pair (B i)).comm⟩,
      inner_eq_zero_of_isLimit (fun i => (T i).comm) (fun i => (T i).closed) tr orth lim, fun Y m =>
        SitedFieldEmbedding.range_uprod (𝒰 := 𝒰) (fun i => (B i).near.emb) ▸ single_uprod single ((SitedFieldEmbedding.range_uprod _).le m)⟩ η
    rw [real_inner_comm, far, real_inner_comm] at zero
    have : D - τ.prim v = 0 := inner_self_eq_zero (𝕜 := ℝ) |>.1 (by rw [inner_sub_left, zero, orth, sub_self])
    exact ⟨v, sub_eq_zero.1 this ▸ far⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
