import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.RationalMinimisers
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergForms.Entropy
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology SteinbergRankThree.Entropy

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var) {ι : Type} [Finite ι]
  {U : Set Site} {L K R A C Y : Ω.Sub Unit} {p ε : ℝ}

theorem eventually_rawHull_le {A : Ω.Sub ι} {A'} (a : v.Values A A') (C) (q : 0 ≤ p) (e : 0 < ε) :
    ∀ᶠ y in S.generic, rawHull v.const p A ⊥ ≤ exc (A' y) C + p * rk C + ε := by
  have e : 0 < ε / 5 := by positivity
  obtain ⟨n, T, ψ, R, m, c, d, near⟩ := v.exists_expr_values a e
  have wide (i) := (m i).2.toWide
  obtain ⟨b, h⟩ := S.abs_relImage wide
  obtain ⟨w, pos, fits, small⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all.2 fun i => eventually_ge_atTop ‖S.bound • (ψ i).peak‖).and
    ((tendsto_id.const_div_atTop b).eventually_le_const e))).exists
  obtain ⟨U, u, oR, oC⟩ := Site.exists_large ((eventually_on R).and (eventually_on C))
  obtain ⟨W, mem, eq, off⟩ := v.exists_frame_off (u.union (Set.countable_iUnion fun i => (T i).countable)) (Width.pos_const.2 pos)
  obtain rfl : W.width.least = w := by simp [eq]
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off
  replace h (X r) := h W (v.subset mem) off.2 R X r (On.compl oR off.1)
  have const : v.const (R.relImage (W.diagonals T ψ) ⊓ W.space.pow ι) := v.const.inf (Class.relImage _ c
    (Class.pi _ fun i => v.const_D mem (m i).1 (off.2 i) ⟨v.subset mem, (m i).2.small, Width.le_of_norm_le (fits i)⟩ (m i).2)) (Class.pow _ (v.const_space mem))
  generalize R.relImage (W.diagonals T ψ) ⊓ W.space.pow ι = B at h const
  have cost : IsConstantSystemSumCost v.const fun X => exc B X / rk W.space := ⟨Unit, inferInstance, fun _ => (rk W.space)⁻¹, fun _ => B, rk B / rk W.space, 0,
    fun _ => ⟨by simp, const⟩, fun X => by simp [excess_eq_rank_sub_rank_inf₂]; ring⟩
  obtain ⟨E, -, k, min⟩ := cost.exists_min W.sitesᶜ
  obtain ⟨r, lim⟩ := S.exists_tendsto_relImage wide R C
  have lo := (abs_le.1 (h _ _ (k p).2 (v.tendsto_excess₂ (v.values_relImage c (v.values_block (fun i => (m i).1) ψ)) (v.values_const (k p).1)))).1
  have hi := (abs_le.1 (h _ _ (On.compl oC off.1) lim)).2
  filter_upwards [near, lim.eventually_const_lt (sub_lt_self r e)] with y near lim
  rw [dist_comm] at near
  grw [rawHull_le q (k p).1, excess_bot₂, excess_triangle₄ A (R.relImage (Frame.block T ψ v.pt)), excess_le_dist₂ A]
  grw [excess_triangle₄ _ (A' y), excess_le_dist₂ _ (A' y)] at lim
  linarith [min p C (On.compl oC off.1), show b / W.width.least ≤ _ from small]

theorem rawHull_le_exc_div_add (oL : On U L) (oK : On U K) (oR : On U R) (oA : On Uᶜ A) (oC : On Uᶜ C) (l : v.const L) (r : v.const R)
    (y : v.const Y) (k : v.field K) (a : v.field A) (c : v.field C) (rel : R ≤ K) (yl : Y ≤ L) (yc : Y ≤ K ⊔ C) (q : 0 ≤ p) {n : ℕ}
    (few : 2 * exc L R < n * exc L K) : rawHull v.const p A ⊥ ≤ 3 * exc (L ⊓ A) (K ⊔ Y) / exc L K + p * (n * rk C) := by
  have J : 0 < exc L K := pos_of_mul_pos_right (lt_of_le_of_lt (by simp) few) n.cast_nonneg
  obtain ⟨K', k, oK'⟩ : ∃ K', v.Values K K' ∧ ∀ x, R ≤ K' x ∧ On U (K' x) :=
    let ⟨K', k, o⟩ := v.exists_values k oK
    ⟨_, sup_eq_left.2 rel ▸ k.sup (v.values_const r), fun x => ⟨le_sup_right, Class.sup _ (o x).2 oR⟩⟩
  obtain ⟨A', a, oA'⟩ := v.exists_values a oA
  obtain ⟨C', c, oC'⟩ := v.exists_values c oC
  replace l := v.values_const l
  replace y := v.values_const y
  suffices ∀ N D, On U N → On Uᶜ D → 2 * exc N R < n * exc L K →
      rawHull v.const p A ⊥ ≤ 3 * (exc (L ⊓ A) (K ⊔ Y) + exc Y (N ⊔ D)) / exc L K + p * (rk D + n * rk C) by
    simpa [excess_eq_zero₂.2 yl] using this L ⊥ oL (Class.bot _) few
  clear few
  intro N D oN oD few
  induction n generalizing N D with
  | zero => simp at few; linarith [exc_nonneg N R]
  | succ n ih =>
    by_cases big : ∀ᶠ x in S.generic, exc L K ≤ 2 * exc N (K' x)
    · have t := (((((v.tendsto_excess₂ y (k.sup c)).const_add (exc Y (N ⊔ D))).const_add (exc (L ⊓ A) (K ⊔ Y))).const_mul 3).div_const (exc L K)).add
        ((((v.tendsto_rk c).const_add (rk D)).add_const (n * rk C)).const_mul p)
      refine (ge_of_tendsto t (big.mono fun x big => ?_)).trans_eq (by rw [excess_eq_zero₂.2 yc]; push_cast; ring)
      obtain ⟨rel, o⟩ := oK' x
      have o' := Class.sup _ oD (oC' x).2
      have cut := excess_inf_eq_add₂ N (K' x) R
      rw [inf_eq_right.2 rel] at cut
      have box := inf_sup_pow (On.indep_compl oN o') (On.indep_compl o o')
      rw [Generation.pow_unit] at box
      grw [ih _ _ (Class.inf _ oN o) o' (by push_cast at few; linarith), box, excess_inf_le₂ Y, rk_sup_le]
      gcongr <;> simp
    refine le_of_forall_pos_le_add fun ε e => ?_
    have e := half_pos e
    have t := (((v.tendsto_excess₂ (l.inf a) (k.sup y)).add_const (exc Y (N ⊔ D))).const_mul 3).div_const (exc L K)
    obtain ⟨x, small, hull, rank, err⟩ := ((not_eventually.1 big).and_eventually ((eventually_rawHull_le v a D q e).and
      (((v.tendsto_excess₂ l k).eventually_const_lt (u := 5 / 6 * exc L K) (by linarith)).and (t.eventually_lt_const (lt_add_of_pos_right _ e))))).exists
    suffices exc (A' x) D ≤ 3 * (exc (L ⊓ A' x) (K' x ⊔ Y) + exc Y (N ⊔ D)) / exc L K by
      have : 0 ≤ p * ((n + 1 : ℕ) * rk C) := by have := rk_nonneg C; positivity
      linarith
    have left : exc L K ≤ 3 * exc L (K' x ⊔ N) := by
      linarith [excess_triangle₄ L (K' x ⊔ N) (K' x), excess_sup_le₂ (K' x) N (K' x), excess_self₃ (K' x), not_le.1 small]
    have miss : exc L (K' x ⊔ N) * exc (A' x) D ≤ exc (L ⊓ A' x) (K' x ⊔ Y) + exc Y (N ⊔ D) := by
      rw [← excess_inf_sup_of_on_compl₂ oL (Class.sup _ (oK' x).2 oN) (oA' x).2 oD, sup_assoc]
      grw [excess_triangle₄ _ (K' x ⊔ Y) (K' x ⊔ (N ⊔ D)), excess_sup_sup, excess_self₃, zero_add]
    have := exc_nonneg (A' x) D
    rw [le_div_iff₀ J]; linear_combination 3 * miss + exc (A' x) D * left

end SteinbergForms.Entropy
