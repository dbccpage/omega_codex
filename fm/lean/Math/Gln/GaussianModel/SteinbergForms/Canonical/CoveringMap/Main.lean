import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedSplitting
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.WidthPullback

namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub

theorem tail_le_test {K : Lin} [Tensor K] [ValuedField K] (f : K.Map Unit Unit) {θ} (p : 0 < θ) : tail θ f + test θ .fst f.graph ≤ 1 := by
  have l : (lat f.graph).map .fst ≤ ball 0 ⊓ f.submodulePreimage (ball 0) := le_inf (by grw [lat_le_ball]; exact map_ball_le ..) (by
    rw [Lin.Map.submodulePreimage, Lin.Map.preimage, relPreimage]
    exact map_mono _ (le_inf (inf_le_right.trans fun x m => mem_comap.2 (map_ball_le .snd 0 (Lin.Sub.mem_map.2 ⟨x, m, rfl⟩))) ((lat_le_sub _).trans ((ValuedField.sub.toPHom ⊤).graph_onMap (f := f) trivial).ge)))
  have := le_of_mul_le_mul_left ((mul_test .fst f.graph p).trans_le (len_ball_le_lead (l.trans inf_le_left) p.le)) p
  grw [this, l, inf_le_right, tail, ← gens_twist θ, ← act_twist, gens_act]; simp

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]
  {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V}
  {Φ : Width →L[ℝ] Width}

theorem Dominates.bounded {c : 𝒴.Coverings v Φ} {L : 𝒴.Limit} {j} (h : Dominates v j L.gauss.mean (c.val L)) : Bounded 𝒰 c.map M := fun x ε p => by
  have := 𝒴.countable; have pos := 𝒴.scaled.pos
  have m : v.field x.1.graph := x.2
  have eq {K : Lin} [Tensor K] {A : K.Sub (Unit ⊕ Unit)} (r : rk A = 1) : exc (ker .fst) A = rk (A.map .fst) := by
    have add (A : K.Sub (Unit ⊕ Unit)) : rk (A.map .fst) = rk A - rk (A ⊓ ker .fst) := by rw [← excess_eq_rank_sub_rank_inf₂]; simpa using Lin.Map.rk_image (.ofMat .fst) A
    have := add A
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, show rk (ker .fst : K.Sub (Unit ⊕ Unit)) = 1 by have := add ⊤; rw [show (⊤ : K.Sub (Unit ⊕ Unit)).map .fst = ⊤ from
                          top_unique fun z _ => mem_map.2 ⟨Sum.elim z z, by simp, by simp⟩] at this; simp at this; linarith]; linarith
  by_contra! bad
  obtain ⟨k, slow⟩ := exists_diagonal (l := (𝒰 : Filter I)) (p := fun (m : ℕ) i (k : ℕ) => m ≤ k ∧ ε < (𝒴.Y i).gauss.mean fun y => tail ((k + 1) * M i) (op (c.map i) x y)) fun s =>
    (bad ((s.sup id : ℕ) + 1)).mono fun _ l => ⟨_, fun _ m => ⟨Finset.le_sup (f := id) m, l⟩⟩
  have pk (i) : 0 < (k i + 1) * M i := mul_pos (by positivity) (pos i)
  have bound (i y) : |test ((k i + 1) * M i) .fst (point (c.map i) y x.1.graph)| ≤ 1 := by
    rw [abs_of_nonneg (test_nonneg _ _ (pk i).le), ← graph_op]; exact le_of_add_le_of_nonneg_right (tail_le_test _ (pk i)) (gens_nonneg ..)
  have upper := L.mean_le (ε := 1 - ε) (C := 1) (f := fun i y => test ((k i + 1) * M i) .fst (point (c.map i) y x.1.graph)) (g := fun y => rk ((c.val L y x.1.graph).map .fst))
    bound (.of_forall fun y r t => le_of_tendsto ((tendsto_test_atTop ..).comp tendsto_natCast_atTop_atTop) ((eventually_gt_atTop 0).mono fun m q =>
      le_of_tendsto_of_tendsto (V.tendsto_test _ _ (Nat.cast_pos.2 q)) t ((slow m).mono fun i l => test_le_test _ (mul_pos (Nat.cast_pos.2 q) (pos i))
        (mul_le_mul_of_nonneg_right (by norm_cast; omega) (pos i).le) le_rfl)))
    ((slow 0).mono fun i l => by
      refine (Weight.mono _ (g := fun y => 1 - tail ((k i + 1) * M i) (op (c.map i) x y)) (fun y => ?_) ⟨1, bound i⟩).trans (by rw [Weight.map_sub, mean_const]; linarith [l.2])
      exact le_sub_iff_add_le'.2 (by simpa only [graph_op] using tail_le_test (op (c.map i) x y) (pk i)))
  obtain ⟨N, _, _, _, _, _, S', a, u, f, -, -, -, -, -, e⟩ := v.toGround.exists_baseChange j
  have lower := h a (SteinbergForms.Sections.onField f) (fun c => (SteinbergForms.Sections.onField_const f c).trans (e c)) _ m (ker .fst)
  have rank (y) : rk (c.val L y x.1.graph) = 1 := V.rk_lim_eq (tendsto_const_nhds.congr fun i => .symm (((point (c.map i) _).rk_eq m).trans (by simp)))
  rw [show a (ker .fst : V.K.Sub (Unit ⊕ Unit)) = ker .fst from (a.map_comap ..).trans (congrArg _ a.map_bot), eq ((PartialRankEmbedding.rk_eq _ m).trans (by simp)), ← PHom.map_map _ _ m, PartialRankEmbedding.rk_eq _ (v.field.map m), show x.1.graph.map .fst = ⊤ from
    top_unique fun z _ => mem_map.2 ⟨Sum.elim z fun _ => x.1 (z ()), show x.1.graph.Rel z _ by simp, by simp⟩] at lower
  simp only [eq (rank _), rk_top, Nat.card_unique, Nat.cast_one] at lower; linarith

end SteinbergForms.Canonical.Map
