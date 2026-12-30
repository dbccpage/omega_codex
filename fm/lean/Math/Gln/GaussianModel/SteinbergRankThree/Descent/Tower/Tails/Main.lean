import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.JetTails.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Tails.GenericPointTails
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Tails.Rigidity

namespace SteinbergRankThree.Descent.Tower.Tails
open GaussianFoundations Maass Varieties Filter Topology RankTwoForms RankTwoForms.Tails

variable {K : Ground} (O : Origin₃ K)

theorem exists_rigid_block {ε : ℝ} (e : 0 < ε) : ∃ M, ∀ᶠ B : Ball in atTop, ∀ (L : Ground) (f : K.Hom L) (u : ℕ → ℕ), Tendsto u (hyperfilter ℕ) atTop → ∀ a,
    ∃ w t G H, IsBlock (L.scaled u) a ε M w t G H ∧ ∀ l : ℕ, ∃ Z, (L.scaled u).Line Z ∧ ∀ T : MovingFatPoint (O.map f) B u, T.Serves Z →
      ∀ᶠ n in hyperfilter ℕ, Block.RigidAt (T.probe n) (T.mass n) (14 * (1 / (l + 1))) (Z n) (G n) (H n) := by
  obtain ⟨M, -, m, block⟩ := O.axioms.blocks ε e
  refine ⟨M, (eventually_all.2 fun a => eventually_ge_atTop ⟨{.ofIndex (m a)}, 1, one_pos⟩).mono fun B small L f u top a => ?_⟩
  obtain ⟨w, t, N, A, E, block, g, le, steady⟩ := block L (f.comp O.hom) u top a
  refine ⟨w, t, _, _, block, fun l => ?_⟩
  obtain ⟨Z, b, box, spanned⟩ := exists_spanned g (ε := 1 / (l + 1)) (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨Z, box.line, fun T z => ?_⟩
  rw [show (14 : ℝ) = 7 * 2 by norm_num, mul_assoc]
  exact eventually_rigid z g.over block.rational.over le (by positivity) spanned <|
    leak_rigidityDefect_le_excess_add_of_steady T.small top (by rw [Origin₃.prod_singleton, Origin₃.member, Member.index_ofIndex]) (small a) steady (by positivity)

theorem _root_.RankTwoForms.Origin₃.eventually_hasTails {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ E in atTop, ∃ C : ℕ, ∀ᶠ β in 𝓝[>] 0, ∀ p {L} (e : K.Hom L), (O.map e).HasTails ⟨E, β, p⟩ δ (β⁻¹ ^ C) := by
  obtain ⟨ε, e0, small, le⟩ : ∃ ε > 0, 2000 * ε ≤ 1 ∧ 90 * ε ≤ δ := ⟨min δ 1 / 2000, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  obtain ⟨M, block⟩ := exists_rigid_block O e0
  obtain ⟨B, block⟩ := eventually_atTop.1 (block.and O.eventually_small)
  filter_upwards [eventually_ge_atTop B.members] with E sub
  obtain ⟨C, mass⟩ := O.exists_le_weight E
  refine ⟨C + 1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT B.pos, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (1 : ℝ),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop ((1000 * phaseConst ε (max M 3)) ^ 3 * (‖(K.S.cls (O.prod E)).1‖ + 3) ^ 3)]
    with β ⟨_, radius⟩ one large p L e u f X b axis box lt
  obtain ⟨block, ball⟩ := block ⟨E, β, p⟩ ⟨sub, radius⟩
  by_cases top : Tendsto u (hyperfilter ℕ) atTop
  swap; exact ⟨∅, by simp, by simp, fun T => (top T.top).elim⟩
  choose w t G H block Z line rigid using block L e u top
  choose s count boxes supplies using fun a => ((block a).mono (le_max_left M 3)).exists_supplies axis
  let 𝓛 := Submonoid.closure (insert X (⋃ a, .range (Z a) ∪ s a))
  have mem (a) : .range (Z a) ∪ s a ⊆ 𝓛 := fun _ h => Submonoid.subset_closure (.inr (Set.mem_iUnion.2 ⟨a, h⟩))
  have lines (Y) (h : Y ∈ 𝓛) : (L.scaled u).Line Y := by
    induction h using Submonoid.closure_induction with
    | one => exact .one
    | mul _ _ _ _ x y => exact x.mul y
    | mem Y h =>
      obtain rfl | h := h
      · exact box.line
      obtain ⟨a, ⟨l, rfl⟩ | h⟩ := Set.mem_iUnion.1 h
      exacts [line a l, (boxes a _ h).choose_spec.line]
  refine ⟨𝓛, countable_closure ((Set.countable_iUnion fun a => (Set.countable_range _).union (count a)).insert _), lines, fun T serves d x i x1 l => ?_⟩
  have ready : Ready T.points 𝓛 f ε (max M 3) := by
    refine ⟨e0, small, le_max_right .., fun X h => (serves X h).good, fun a => ⟨_, _, _, _, supplies a _ fun _ h => mem a (.inr h), fun η η0 => ?_⟩⟩
    obtain ⟨l, lt⟩ := exists_nat_one_div_lt (show 0 < η / 14 by positivity)
    have z := mem a (.inl ⟨l, rfl⟩)
    exact ⟨_, z, (rigid a l T (serves _ z).toServes).mono fun n h => h.mono (T.mass_pos n).le (by linarith)⟩
  have within : Within (L.scaled u) 𝓛 f (d ·) _ := ⟨X, Submonoid.subset_closure (.inl rfl), b, d, box, lt, fun _ => le_rfl, rfl⟩
  refine ((ready.good _ (ready.mem within)).rational.upper_anti i (by positivity) (by nlinarith)).trans <|
    (ready.upper_le (K := (‖(K.S.cls (O.prod E)).1‖ + 3) ^ 3 * β⁻¹ ^ C) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg (K.S.cls (O.prod E)).1]))
      (one_le_pow₀ one)) (fun y y1 Y h => ?_) x1 (fun k => ⟨(d k).cast_nonneg, l k⟩) within).trans (by grw [pow_succ' β⁻¹, ← mul_assoc, large])
  obtain ⟨c, box, le⟩ := h.box axis
  grw [MovingFatPoint.points_jets, (serves _ (ready.mem h)).deg_le_sq box y1 le i, ball.proper.weight_map e, ← mass _ ball rfl]
  simp [Origin₃.prod_map, Balls.cls_map e (O.fixed_prod _), div_eq_mul_inv]

end SteinbergRankThree.Descent.Tower.Tails
