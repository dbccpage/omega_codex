import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.NumeratorCounts

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim gauss)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

omit [SteinbergRankThree.Datum] in
theorem exists_good {β : Type*} {l : Filter ℕ} {𝒴 : ℕ → Filter β} {p : ℕ → β → Prop} (h : ∀ᶠ k in l, ∀ᶠ y in 𝒴 k, p k y) :
    ∃ good : ℕ → Set β, (∀ k, good k ∈ 𝒴 k) ∧ ∀ᶠ k in l, ∀ y ∈ good k, p k y :=
  ⟨fun k => {y | (∀ᶠ y in 𝒴 k, p k y) → p k y}, fun _ => eventually_imp_distrib_left.2 id, h.mono fun _ h _ k => k h⟩

theorem _root_.SteinbergForms.Filling.Limit.Level.Eventually.top {C : Common L} {P p} (h : Level.Eventually C P p) {D : α → Divisor (m + 1)} (a : ∀ j, (D j).Ample) :
    Level.Eventually C P fun N => p N ∧ ∀ j, N.copies * (N.sec (1, 0) (D j) (D j)).top.rank ≤ (D j).volume := by
  filter_upwards [h, eventually_all.2 fun j => Level.eventually_ready (C := C) (P := P) (1, 0) (a j),
    eventually_all.2 fun j => Level.eventually_full (C := C) (P := P) (1, 0) (a j) (a j)] with q h r f
  filter_upwards [h, eventually_all.2 r, eventually_all.2 f] with X h r f
  filter_upwards [h, eventually_all.2 r, eventually_all.2 f] with Q h r f x y
  exact ⟨h x y, fun j => (f j x y (r j x y)).trans_le (by
    rw [min_self, min_self, ← Limit.Levels.volume_eq (a j)]
    exact mul_le_of_le_one_left (volume_nonneg _) (pow_le_one₀ (sub_nonneg.2 P.margin_lt_one.le) (sub_le_self _ P.slack_pos.le)))⟩

theorem Close.cast {f : ι → κ → Bop K} {s v ρ'} (e : ρ = ρ') (h : Close f s v ρ lo hi t δ ε) : Close f s v ρ' lo hi t δ ε := e ▸ h

theorem exists_form_sites (a : X.forms) (k) : ∃ F ⊆ (L.sites ∪ X.sites)ᶜ, F.Countable ∧ ∀ y, (a.1 k y).On F :=
  let ⟨_, _, c, o⟩ := AnnulusStageData.mem_sited a.2.1.1 k; ⟨_, inter_subset_right, c.mono inter_subset_left, fun y => (o y).inter (Region.on_form a k y)⟩

namespace FineListLimitData
variable {V : ℕ → Finset Rim} {d : ℕ → Leaf.Side → ℝ} (P : FineListLimitData X V d) [Fence W]

theorem eventually_base : ∀ᶠ i in P.𝒰, ∀ l, ∀ z ∈ (P.list i).piece l, ‖z.base - ((P.list i).rim l).centre‖₊ ≤ Leaf.pw ((P.list i).rim l).depth :=
  P.long (P := fun _ Y => ∀ l, ∀ z ∈ Y.piece l, ‖z.base - (Y.rim l).centre‖₊ ≤ Leaf.pw (Y.rim l).depth) fun _ =>
    (Setting.eventually_generic (p := fun (c : Rim) z => ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth) fun c _ => (Leaf.Grids.same_base ((gauss m).over c) c.centre).2.2.mono
      fun _ e => e.trans_le (by simp [Leaf.Rim.size, Leaf.Vertex.over]))

theorem eventually_small {a : X.forms} {F} (p : F ∈ poles (coords m)) (h : X.AnnulusValuationGe a.1 (low ·.2 F)) (pδ : 0 < δ) (pη : 0 < η) :
    ∀ᶠ i in P.𝒰, ∀ l, Small (-δ) η (a.1 i.1 ((P.list i).point l)) := by
  filter_upwards [P.tendsto.eventually (h ⟨_, P.interior, 0, min δ η, lt_min pδ pη⟩), P.eventually_zone (coords m)] with i h z l
  exact (h _ (z l).2).mono (by simp [low_eq_zero (z l).2.2.2 p, pδ.le]) (min_le_right ..)

theorem Over.exists_on {discs r D x N} (h : P.Over discs r W D x N) {Ω : Set Site} (room : (Ω \ (L.sites ∪ X.sites)).Infinite) (Q : ℕ → ℕ)
    (big : ∀ k, P.zone W ⊆ region X.A W (Q k)) (rad : ∀ᶠ k in X.𝒦, ∀ c ∈ discs k, Leaf.pw c.depth ≤ r) : ∃ S : ℕ × ℕ → L.Fun,
      (limitBoundedOperator P.pow fun i => ∑ c : discs i.1, P.above i c (S i)).lattice = N ∧ ∀ᶠ i in P.𝒰, L.left P.scale (S i) = S i ∧ (S i).On (L.sites ∪ X.sites ∪ Ω) ∧
        ∀ c ∈ discs i.1, Deep 0 (P.above i c (S i)) ∧ let Y := {z ∈ region X.A W (Q i.1) | ‖z.base - c.centre‖₊ ≤ r}
          (S i).IsSection Y (Q i.1) ∧ (S i).IsBoundedByPow univ Y fun z => Leaf.pw (low z D - x / (discs i.1).card * (Leaf.Potential.lg (c.size z.base) + c.depth)) := by
  obtain ⟨S, e, k⟩ := h.out (Q ·.1)
  choose U cU oU using (S · |>.exists_on)
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (L.countable.union X.countable) (countable_iUnion cU) room
  have f (s) (i : s ∈ L.sites) := fix s (.inl i)
  refine ⟨fun i => (L.copy g f).map (S i), ?_, ?_⟩
  · simp only [above, fun i l => (P.jets i l).read_copy f (S i) fix, ← Finset.smul_sum]
    rw [limitBoundedOperator_perm, ← h.move_eq fix, ← e]; simp [part_eq, above]
  filter_upwards [k, P.eventually_base, P.eventually_zone W, P.tendsto.eventually rad] with i ⟨cut, k⟩ base zone rad
  refine ⟨by rw [← P.on_scale.fixed fun s i => fix s (.inr i), ← (L.copy g f).left _ P.proj_scale.2.1, cut], ((L.copy g f).on_iff.2 (oU i)).mono
    (((image_mono (subset_iUnion U i)).trans into).trans (by grind)), fun c j => ?_⟩
  have le := (Setting.le_copy f).2 (k c j).2
  refine ⟨.sum fun ⟨l, e⟩ _ => Limit.deep_iff_nnnorm_le_power.2 ((P.jets i l).le (le.mono (subset_univ _) (fun z a => ⟨big _ ((zone l).1 a.1), (e ▸ base l z a.1).trans (rad c j)⟩)
    fun z a => ?_)), (Setting.isSection_copy f).2 (k c j).1, le⟩
  simp [low_eq_zero ((zone l).1 a.1).2 h.pole, Leaf.Rim.size, e ▸ base l z a.1]

end FineListLimitData

set_option maxHeartbeats 800000 in
theorem Region.Staged.compare (X : Region L) (pε : 0 < ε) : ∃ B : ℝ, ∀ {ι κ ν : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Finite ν] {K' : Lin} [Tensor K'] [ValuedField K']
    {𝒴} {W : Walls m} [Fence W] {D : κ → _} {E : ι → _} {q : ι → κ → X.forms} {M : K'.Mod ν} {v : ℝ}, X.Staged 𝒴 W D E q M v → M ≲ ball 0 → 0 < v →
    (∀ j, (Sum.elim E D j).Ample ∧ Sum.elim E D j ∈ poles W) → (∀ i j, ∃ F ∈ poles (coords m), X.AnnulusValuationGe (q i j).1 (low ·.2 F)) → ∀ {Y}, Interior X.A ∅ Y →
      ∀ (w) {t t' : ℝ} {r : ℝ≥0}, 0 < r → 0 ≤ t → t < t' → ∀ᶠ s : Sample X in samples X 𝒴 Y w, ∀ x ∈ Ioo 0 w, B * t' ≤ x → ∀ R : ι ⊕ κ → s.P.pow.K.Mod Unit,
        (∀ j, s.P.Over s.discs r W (Sum.elim E D j) x (R j)) → (∀ j, R j ≤ ball 0) ∧
          let ours (t : ℝ) : ℝ := rk (lead t ((toMap (K := s.P.pow.K) (.of fun (i : ι) (j : κ) => s.P.values (q i j))).act (directSum₄ fun j : κ => R (.inr j)))) / (s.P.unit * x)
          ours t ≤ rk (lead t' M) / v + ε * ∑ j, (Sum.elim E D j).volume ∧ rk (lead t M) / v ≤ ours t' + ε * ∑ j, (Sum.elim E D j).volume := by
  by_cases room : ∃ N ∈ 𝓝 1, X.Z.O * N ⊆ L.window; swap; · exact ⟨0, fun h => (room h.1).elim⟩
  obtain ⟨e, pe, le⟩ := exists_between (lt_min (div_pos pε (show 0 < 22 by simp)) (inv_pos.2 two_pos))
  obtain ⟨eε, half⟩ := lt_min_iff.1 le
  obtain ⟨B, pB, join⟩ := eventually_joined X room pe
  use B; intro ι κ ν _ _ _ _ K' _ _ 𝒴 W _ D E q M v ⟨_, C, unit, sites, R, lR, μ, pμ, staged⟩ bd pv amp ge Y int w t t' r pr pt lt
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, t' = t + 16 * δ := ⟨(t' - t) / 16, by linarith, by ring⟩
  have vol (j) : 0 < (Sum.elim E D j).volume := Limit.Levels.volume_eq (amp j).1 ▸ pow_pos (mul_pos ((amp j).1 0) ((amp j).1 1)) m
  have size := Finset.sum_pos (s := .univ) (fun j _ => vol j) Finset.univ_nonempty
  have int' : Interior X.A W {z ∈ Y | ∀ l ∈ W, z.wall l.1 l.2 = 1} := int.imp fun _ h =>
    ⟨h.1, h.2.1.subset (sep_subset ..), 1, one_pos, fun _ k => ⟨(h.2.2.choose_spec.2 k.1).1, fun l i => (k.2 l i).ge⟩⟩
  obtain ⟨Q₀, sub⟩ := int'.eventually.exists
  obtain ⟨s₀, ps, join⟩ := join _ W (Sum.elim E D) C _ (t + 16 * δ) δ R μ amp sites int'.choose_spec.2.1 (fun _ => And.right) ⟨pδ, by linarith⟩ lR pμ
  have small (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ η in 𝓝[>] 0, a * η ≤ b := nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p)
  obtain ⟨η, ⟨pη, ηδ⟩, ⟨-, ηs⟩, ⟨-, ηe⟩, err⟩ := (Eventually.and (Ioc_mem_nhdsGT pδ) <| Eventually.and (Ioc_mem_nhdsGT ps) <|
    Eventually.and (Ioc_mem_nhdsGT (half_pos (mul_pos pδ (mul_pos pe size)))) <| eventually_all.2 fun j =>
      small (Fintype.card ι * (4 * ((w * w) ^ m * w / (B * (t + 16 * δ))) + 2)) (mul_pos pe (vol (.inr j)))).exists
  obtain ⟨U, ρ, pos, staged⟩ := staged (t + 16 * δ) {t, t + δ, t + 5 * δ, t + 5 * δ + δ} η pη
  have pρ (k) : 0 < min (ρ k) r := lt_min (pos k).2 pr
  choose M₀ join using fun k => eventually_atTop.1 ((join _ (pos k).1 _ (pρ k) w).and ((Cells.tendsto_wide.eventually (Ioc_mem_nhdsGT (pρ k))).and (eventually_gt_atTop 0)))
  obtain ⟨good, mem, staged⟩ := exists_good (staged Q₀)
  refine ⟨good, M₀, mem, fun ⟨discs, P⟩ inY thick hd x ⟨px, xw⟩ big N ov => ?_⟩
  dsimp only at inY thick hd N ov ⊢
  have pu := P.unit_pos
  have zone : P.zone W ⊆ {z ∈ Y | ∀ l ∈ W, z.wall l.1 l.2 = 1} := fun _ => And.imp_left (inY ·)
  have rad : ∀ᶠ k in X.𝒦, ∀ c ∈ discs k, Leaf.pw c.depth ≤ min (ρ k) r := hd.mono fun k h c i => le_trans (by
    have := (h.2.2 c i).2; rify at this; rw [Limit.coe_power₂]; gcongr; exacts [Leaf.ell_gt.le, by linarith [(discs k).card.cast_nonneg (α := ℝ)]]) (join k _ h.2.1).2.1.2
  have close : ∀ᶠ k in X.𝒦, ∀ᶠ Q in atTop, ∀ c ∈ discs k, ∀ᶠ f in fine G, P.Closes W D E q {z ∈ Y | ∀ l ∈ W, z.wall l.1 l.2 = 1} (min (ρ k) r) c k (x / (discs k).card)
      (rk (lead t M) / v - e * ∑ j, (Sum.elim E D j).volume) (rk (lead (t + 16 * δ) M) / v + e * ∑ j, (Sum.elim E D j).volume) t δ e η Q f := by
    filter_upwards [hd, rad, staged] with k ⟨sV, card, h⟩ rad staged
    refine (eventually_all_finset _).2 fun c i => ?_
    obtain ⟨inA, O, cen, slack, area, level⟩ := staged _ (h c i).1
    obtain ⟨join, -, pos⟩ := join k _ card
    obtain ⟨N, ⟨j, top⟩, b, u, A, acts, near⟩ := level _ ((join x ⟨big, xw.le⟩ c O (h c i).2 inA cen (slack.trans ηs)
      ((Metric.closedBall_subset_closedBall (min_le_left ..)).trans area)).top (amp · |>.1))
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, div_eq_inv_mul] at near
    have k {t} (a b) := lead_near (t := t) (Bop.act_toMap_within A) bd N.copies_pos.le (inv_pos.2 pv).le pδ (le_trans a ηe) (le_trans b ηe)
    refine P.close (j b) acts unit sites sub cen ⟨rad c i, min_le_left ..⟩ (by linarith) pt ⟨pe.le, half.le⟩ ⟨pη.le, ηδ⟩ (by positivity) top (sV i) ?_ err ?_ ?_
    · have := px.trans xw; grw [← big]; simp [thick, Leaf.Rim.volume]; field_simp; rfl
    · rw [div_eq_inv_mul, sub_le_iff_le_add]; exact (k near.1 near.2.1).2
    · rw [div_eq_inv_mul]; exact (k near.2.2.1 near.2.2.2).1.trans (by gcongr _ * rk (lead ?_ M) + _; linarith)
  obtain ⟨Qs, mQ, close⟩ := exists_good close
  choose Q iQ large using fun k => (Eventually.and (mQ k) (P.interior (W := W)).eventually).exists
  obtain ⟨fs, mf, close⟩ := exists_good (close.mono fun k h => (eventually_all_finset _).2 (h _ (iQ k)))
  choose F sF cF oF using fun p : ι × κ × ℕ => exists_form_sites (q p.1 p.2.1) p.2.2
  obtain ⟨Ω, cΩ, iΩ, dΩ⟩ := Stage.exists_room ((L.countable.union X.countable).union (countable_iUnion cF))
  rw [disjoint_union_left] at dΩ
  choose S eq hS using fun j => (ov j).exists_on P (by rwa [dΩ.1.symm.sdiff_eq_left]) Q large (rad.mono fun _ h c i => (h c i).trans (min_le_right ..))
  have deep (j) : ∀ᶠ i in P.𝒰, Deep 0 (∑ c : discs i.1, P.above i c (S j i)) := (hS j).mono fun _ h => .sum fun c _ => (h.2.2 c c.2).1
  have full (j) : ∀ᶠ i in P.𝒰, (1 - e) * (P.unit * x) * (Sum.elim E D j).volume ≤ (∑ c : discs i.1, P.above i c (S j i)).count δ := by
    by_contra h
    have := (lead_limit (fun _ => Bop.lattice_within _) (Bop.lattice_within _) (tendsto_len_limitBoundedOperator P.pow · (limited (deep j))) pδ).1
      ((Ultrafilter.eventually_not.2 h).mono fun _ => le_of_not_ge)
    rw [eq, lead_zero] at this; linarith [(ov j).full, mul_pos (mul_pos pe (mul_pos pu px)) (vol j)]
  obtain ⟨ζ, pζ, lζ⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => small (Fintype.card ι) (mul_pos (mul_pos pe (mul_pos pu px)) (vol j)))).exists
  choose _ pole ge using ge
  have sm {η} (p : 0 < η) := eventually_all.2 fun a => eventually_all.2 fun b => P.eventually_small (pole a b) (ge a b) pδ p
  have H := (P.tendsto.eventually (close.and hd)).and <| (P.small (P := fun k f => f ∈ fs k) mf).and <| (sm pη).and <| (sm pζ).and <| (P.eventually_zone W).and <|
    P.eventually_base.and <| (eventually_all.2 hS).and (eventually_all.2 full)
  replace H := H.mono fun i ⟨⟨close, hd⟩, f, s, s', z, base, hS, full⟩ => (close_sum (ρ := P.unit * x) (s := fun c j => P.above i c (S j i)) (P.orth_part i (discs i.1))
    (fun c => Close.cast (ρ := P.unit * (x / (discs i.1).card)) (by simp [mul_div_assoc]) <| close _ f c c.2 i (S · i) _ _ rfl rfl ((L.countable.union X.countable).union cΩ) (countable_iUnion cF)
      ((subset_compl_iff_disjoint_right.1 (iUnion_subset sF)).union_right dΩ.2) subset_union_left (fun a b y => (oF (a, b, i.1) y).mono (subset_iUnion F _))
      (fun l => ⟨(z l).2.imp_right (zone ·), base l, (s · · l)⟩) (fun j => ((hS j).2.2 c c.2).1) fun j =>
        have l : {z ∈ region X.A W (Q i.1) | ‖z.base - c.1.centre‖ ≤ min (ρ i.1) r} ⊆ {z ∈ region X.A W (Q i.1) | ‖z.base - c.1.centre‖₊ ≤ r} :=
          fun _ => And.imp_right (·.trans (min_le_right ..))
        ⟨(hS j).1, (hS j).2.1, ((hS j).2.2 c c.2).2.1.mono l le_rfl, ((hS j).2.2 c c.2).2.2.mono (subset_univ _) l fun _ _ => le_rfl⟩)
    (by simpa using (join _ _ hd.2.1).2.2.ne') (fun _ _ _ => P.part_diag ..) (fun c j => ((hS j).2.2 c c.2).1) (η := ζ)
    (fun a b => ((P.blocks i).small (L.countable.union X.countable) (fun _ => Region.on_form ..) (s' a b)).mono le_rfl (by simp [← Finset.mul_sum, P.sum_rank]))
    lζ full pδ.le pt (le_of_lt pζ)).2
  have lim := tendsto_len_matrix P.pow fun a b => (P.limited_diag (q a b)).mul (limited (deep (.inr b)))
  simp only [fun a b => limitBoundedOperator_mul P.pow (P.limited_diag (q a b)) (limited (deep (.inr b))), act_lattices (K := P.pow.K), eq] at lim
  have k {ε t θ : ℝ} := lead_limit (ε := ε) (t := t) (θ := θ) (fun _ => Bop.act_toMap_within _)
    (((directSum_bounded fun j => eq (.inr j) ▸ Bop.lattice_within _).act _).trans (Bop.act_toMap_within _)) lim
  have := mul_lt_mul_of_pos_right eε size; have := mul_pos pe size
  refine ⟨fun j => eq j ▸ Bop.deep_iff.1 (norm_limitBoundedOperator_le _ (deep j)), ?_, ?_⟩
  · exact ((div_le_iff₀' (mul_pos pu px)).2 ((k (lt_add_of_pos_right t pδ)).1 (H.mono fun _ => And.left))).trans (by linarith)
  · exact sub_le_iff_le_add.1 (((le_div_iff₀' (mul_pos pu px)).2 ((k (θ := t + 16 * δ) (by linarith : t + 9 * δ + δ < _)).2 (H.mono fun _ => And.right))).trans' (by linarith))

end SteinbergForms.Filling.Stokes
