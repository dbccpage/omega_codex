import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.SystemMultiplicities
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.Boxes

namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Rectangles
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Quadrics S f} {c : Fin 2 → ℝ} {A α β ε : ℝ}

theorem IsSlim.fullSides {q T p} (h : Q.IsSlim q T p A ε) (a : α ∈ Set.Icc 0 A) (b : β ∈ Set.Icc 0 A) (A1 : 1 ≤ A) (e : 0 ≤ ε) (U) :
    Q.FullSides ((Q.plain (blocksOf p α β) * T).map red) ((sysOver S f (S.prod (blocksOf p α β))).rank * q.1.rank) q.2 U A p α β ε := by
  have top : A ∈ Set.Icc 0 A := ⟨by positivity, le_rfl⟩
  have := h.pos; have := h.rank_pos
  have key {a b a' b' : ℝ} (u v : ℝ) {μ δ} (m : a ∈ Set.Icc 0 A) (n : b ∈ Set.Icc 0 A) (le : ε ≤ δ) (price : μ = a * b)
      (eq : blocksOf p u v + blocksOf p a b = blocksOf p α β + blocksOf p a' b') :
      Q.Full ((Q.plain (blocksOf p α β) * T).map red) ((sysOver S f (S.prod (blocksOf p α β))).rank * q.1.rank) q.2 U p a' b' μ δ := by
    have := m.1; have := n.1
    have k := ((h.full a m b n).mono (U' := U) (by simp) le_rfl le).mul_left (Q.hasRank_blockFibre Q.w p u v).le (Sys.rank_nonneg _)
    have r := congr((1 / 2 : ℝ) ^ Multiset.card $eq)
    simp only [Multiset.card_add, pow_add] at r
    simp only [Full, blockFibre, ← Samp.map_mul, mul_right_comm _ T, ← Q.plain_add, eq, price, rank_sysOver, S.rank_prod] at k ⊢
    linear_combination k + δ * q.2 * q.1.rank * r
  refine ⟨key 0 0 a b le_rfl rfl (add_comm ..), key 0 β a top (by nlinarith) (mul_comm ..) ?_, key α 0 top b (by nlinarith) rfl ?_⟩
  · rw [blocksOf_split p α A, blocksOf_split p α β]; abel
  · rw [blocksOf_split p A β, blocksOf_split p α β]; abel

theorem box_of_rulers (r : Q.fibres.HasWideGeneratingCuts ∧ Q.fibres.swap.HasWideGeneratingCuts) (c0 : ∀ i, 0 < c i) (e : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ F,
    (∃ B, Height.IsBox (S.surf.map f).V.height B c ε ε ∧ ∏ i, B i = F) ∧
      ∃ M, Q.IsLattice Q.w F M ∧ ∀ U, Q.HasRect (M.map red) F.rank U a p ((1 - ε) * c 0) ((1 - ε) * c 1) ε := by
  obtain ⟨δ, (δ0 : 0 < δ), h⟩ := (eventually_mem_nhdsWithin.and (hasRect_of_fullSides r (c0 0) (c0 1) (c0 0) (c0 1) e)).exists
  obtain ⟨τ, ⟨t, le⟩, box⟩ := (Eventually.and (Ioc_mem_nhdsGT (by positivity : 0 < δ / 24)) (pads_isBox S f c0 e)).exists
  refine h.mono fun a h => ?_
  obtain ⟨A, h, A1, big⟩ := (h.and ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_ge_atTop (c i)))).exists
  have mem i : c i ∈ Set.Icc 0 A := ⟨(c0 i).le, big i⟩
  filter_upwards [h, box, Q.eventually_exists_isSlim A t δ0, eventually_abs_degree_blocksOf_sub_le A (half_pos δ0)] with p h box ⟨T, good⟩ deg
  obtain ⟨l, _, fine, all⟩ : ∃ l : Filter _, l.NeBot ∧ l ≤ S.variety.pads τ ∧ ∀ᶠ q in l, Q.IsSlim q (T q) p A δ :=
    ⟨_, frequently_iff_neBot.1 ((frequently_tilt_le S t).and_eventually good), inf_le_left,
      mem_inf_of_right fun q ⟨k, g⟩ => g fun i Λ l => (k i Λ l).trans (by linarith)⟩
  have k C : Computes S f l τ 0 C := fun X x d Λ m h lt => fine (computes_pads S f t C X x d Λ m h lt)
  have m := Q.isLattice_plain Q.w (blocksOf p (c 0) (c 1))
  replace deg i := (degrees_prod_le S f _ i).trans (sub_le_iff_le_add.1 (le_of_abs_le (deg _ (mem 0) _ (mem 1) i)))
  obtain ⟨-, h⟩ := h (k _) t (by linarith) (by positivity) le_rfl (fixed_prod S f _) m .univ
    (by grw [← add_mul, mass_add_compl, Fin.sum_univ_two, deg, deg]; simp; linarith)
    (all.mono fun _ g => have s := g.fullSides (mem 0) (mem 1) A1 δ0.le; ⟨g, s _, s _⟩)
  obtain ⟨q, g, h, box⟩ := (all.and (h.and (fine box))).exists
  have n := m.mul g.lattice
  rw [above_univ] at h
  exact ⟨_, box, _, n, fun U => hasRect_of_rect (h.cell (.of_hasRank n.fibreRank ((fixed_prod S f _).mul g.fixed).isOver.pos) (Q.above_le U) e.le) n.fibreRank⟩

end RankTwoForms.Points.Quadrics
