import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions

noncomputable section
namespace RankTwoForms.SubsystemClass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ε : ℝ} {X Y : SubsystemClass Ω} {C N A A' : Ω.Sub Unit}

def Close (ε : ℝ) (X Y : SubsystemClass Ω) : Prop := ∃ C N A A', subsystemClassMk C N A = X ∧ subsystemClassMk C N A' = Y ∧ dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N A

theorem Close.map (h : Close ε X Y) (σ : SitedFieldEmbedding Ω L) : Close ε (σ.subsystemMap X) (σ.subsystemMap Y) := by
  obtain ⟨C, N, A, A', rfl, rfl, h⟩ := h
  exact ⟨σ C, σ N, σ A, σ A', by simp, by simp, by simpa [← Hom.map_inf]⟩

theorem Close.mul {X' Y' : SubsystemClass Ω} {δ : ℝ} (h : Close ε X Y) (h' : Close δ X' Y') (p : 0 ≤ δ) : Close (ε + (1 + ε) * δ) (X * X') (Y * Y') := by
  obtain ⟨C, N, A, B, rfl, rfl, h⟩ := h
  obtain ⟨C', N', A', B', rfl, rfl, h'⟩ := h'
  obtain ⟨S, s, o⟩ := exists_on_family ![C, N, A, B]
  obtain ⟨T, t, o'⟩ := exists_on_family ![C', N', A', B']
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  replace o' (i) := On.compl (On.image (o' i) g) d
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at o o'
  obtain ⟨c, n, a, b, -⟩ := o
  obtain ⟨c', n', a', b', -⟩ := o'
  rw [← subsystemClassMk_perm g C', ← subsystemClassMk_perm g C', subsystemClassMk_mul c n a c' n' a', subsystemClassMk_mul c n b c' n' b']
  refine ⟨_, _, _, _, rfl, rfl, (dist_triangle _ (N ⊓ perm g N' ⊓ (B ⊔ perm g A')) _).trans ?_⟩
  rw [dist_kernel_inf_sup n a b n' a', excess_inf_sup_of_on_compl₂ n a n' a', inf_comm N (perm g N'), sup_comm B, sup_comm B, dist_kernel_inf_sup n' a' b' (by sites) (by sites)]
  simp only [← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq]
  have : exc N B ≤ (1 + ε) * exc N A := by simp only [excess_eq_rank_sub_rank_inf₂] at h ⊢; linarith [le_of_abs_le (abs_rk_sub_le (N ⊓ A) (N ⊓ B))]
  linarith [mul_le_mul_of_nonneg_right h (exc_nonneg N' A'), mul_le_mul h' this (exc_nonneg ..) (mul_nonneg p (exc_nonneg ..))]

theorem Over.move (x : (subsystemClassMk C N A).Over k F) (a : F A') (d : dist (N ⊓ A) (N ⊓ A') < exc N A) : (subsystemClassMk C N A').Over k F := by
  obtain ⟨c, l, n, -⟩ := over_subsystemClassMk.1 x
  refine over_subsystemClassMk.2 ⟨c, l, n, a, ?_⟩
  rw [excess_eq_rank_sub_rank_inf₂] at *
  linarith [neg_le_of_abs_le (abs_rk_sub_le (N ⊓ A) (N ⊓ A'))]

theorem Close.spot (h : Close ε X Y) (x : X.Over k F) (y : Y.Over k F) (ψ : Spot k F L) : |ψ.share X - ψ.share Y| ≤ ε := by
  obtain ⟨C, N, A, A', rfl, rfl, h⟩ := h
  have a := ψ.share_move x y; have b := ψ.share_move y x
  have e : exc N A' = exc N A + exc (N ⊓ A) A' - exc (N ⊓ A') A := by simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm N A' A]; ring
  have p (U V : Ω.Sub Unit) := mul_nonneg (exc_nonneg U V) (ψ.share_nonneg (subsystemClassMk C N A'))
  have q (U V : Ω.Sub Unit) := mul_le_of_le_one_right (exc_nonneg U V) (ψ.share_le_one y)
  rw [Hulls.dist_inf_eq] at h; rw [e] at a b
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ (over_subsystemClassMk.1 x).2.2.2.2 <;> linarith [p (N ⊓ A) A', p (N ⊓ A') A, q (N ⊓ A) A', q (N ⊓ A') A]

@[simps sites base] def _root_.RankTwoForms.Spot.moving (l : k ≤ F) : Spot k F Ω := ⟨∅, Set.countable_empty, (SitedFieldEmbedding.id _).toPartialFieldEmb _, (SitedFieldEmbedding.id Ω).toSpec.toPSpec _, l, fun _ _ => rfl,
  fun _ _ => On.inl, fun _ _ _ => rfl, fun _ _ y z => (On.indep_compl y z).symm.rk_inf.le⟩

theorem _root_.RankTwoForms.Spot.share_moving (l : k ≤ F) (x : X.Over k F) : (Spot.moving l).share X = X.share := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  rw [Spot.share_subsys _ x (by simp) (by simp) (by simp), share_subsys, ← Hulls.excess_inf_right_of_le₂ (over_subsystemClassMk.1 x).2.1 A]; rfl

theorem Close.share (h : Close ε X Y) (x : X.Over k F) (y : Y.Over k F) (l : k ≤ F) : |X.share - Y.share| ≤ ε := by
  simpa only [Spot.share_moving l x, Spot.share_moving l y] using h.spot x y (.moving l)

end RankTwoForms.SubsystemClass
