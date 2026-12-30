import Gln.GaussianModel.RankTwo.Planes.Shadows.LiouvilleReductions
import Gln.GaussianModel.RankTwo.Planes.Shadows.SupermodularFlags
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Lin.Sub Finset MeasureTheory Filter Topology
variable {L K : Lin} [World L] [Ranked K] {ι B : Type} [Finite ι] {S R : Set Site} {I : L.Sub ι} {φ : Spec L K}

abbrev hat (φ : Spec L K) (y : GaussianFoundations.Flag (L.Sub ι)) : GaussianFoundations.Flag (K.Sub ι) := y.map (.ofSpec φ)

theorem sum_shadow_le {Λ : B → Lin} [∀ j, Ranked (Λ j)] {F : Finset B} {Δ : B → ℝ} {φ : ∀ j, Spec L (Λ j)} (h : Liouville F Δ φ)
    (c : S.Countable) (b : Bdl I) {Z : ∀ j, (Λ j).Sub ι} (z : ∀ j, Span (φ j) S (Z j)) :
    ∑ j ∈ F, Δ j * (rk (φ j I ⊓ Z j) - (hat (φ j) (shadow S (ind I))).meanOn (Z j)) ≤ ht I := by
  obtain ⟨g, e, -, lim⟩ := exists_tendsto_shadow c Set.countable_empty (by simp) I
  have cont (j) : Continuous fun y => (hat (φ j) y).meanOn (Z j) :=
    (lipschitz_meanOn _).continuous.comp (LipschitzWith.mk_one (Map.isSpec_ofSpec (φ j)).dist_le).continuous
  refine le_of_tendsto (tendsto_finsetSum F fun j _ => ((((cont j).tendsto _).comp lim).const_sub _).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with k p
  set X := fun i => perm (g i) I
  have s := sum_sorted_le (X := X) (j := k) (Bdl ·) (fun X => ht X - ∑ j ∈ F, Δ j * rk (φ j X ⊓ Z j)) Bdl.sup Bdl.inf (fun {X Y} x y => by
    have := (sum_le_of_obeysLiouville h (a := fun j => rk (φ j X ⊓ Z j) + rk (φ j Y ⊓ Z j) - rk (φ j (X ⊔ Y) ⊓ Z j) - rk (φ j (X ⊓ Y) ⊓ Z j)) fun j _ _ => by
      have a := rk_sup_add_inf (φ j X ⊓ Z j) (φ j Y ⊓ Z j)
      have b := rectangle ((φ j).inf_le X Y) (le_top (a := Z j))
      have : rk (φ j X ⊓ Z j ⊔ φ j Y ⊓ Z j) ≤ rk (φ j (X ⊔ Y) ⊓ Z j) := rk_mono (sup_le (by gcongr; simp) (by gcongr; simp))
      rw [← inf_inf_distrib_right] at a; simp only [inf_top_eq, Spec.rk_eq] at b; linarith).trans (sum_inf_le h x y)
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at this; linarith) fun i _ => (subbundle_perm_iff _).2 b
  have l := card_nsmul_le_sum (range k) _ _ fun i _ => sum_le_of_obeysLiouville h fun j _ f => (f.rk_copy_inf (e i) (z j) I).ge
  have n : 0 ≤ ∑ r ∈ range k, ht (sorted X k (r + 1)) := sum_nonneg fun r _ =>
    ht_nonneg (sorted_induction (Bdl ·) Bdl.top Bdl.bot Bdl.sup Bdl.inf (fun i _ => (subbundle_perm_iff _).2 b) _)
  have m (j) : (hat (φ j) ((k : ℝ)⁻¹ • total X k)).meanOn (Z j) = (k : ℝ)⁻¹ * ∑ r ∈ range k, rk (φ j (sorted X k (r + 1)) ⊓ Z j) := by
    rw [← pair_ind, hat, Flag.map_smul, pair_smul_left _ _ (by positivity), pair_ind]
    exact congrArg _ ((integrates_meanOn ..).unique (integrates_total X k (fun Y => rk (φ j Y ⊓ Z j)) (by simp)) (by simp))
  simp only [Function.comp, m, mul_sub, sum_sub_distrib, mul_left_comm (Δ _), ← mul_sum]
  rw [sub_le_comm, le_inv_mul_iff₀ (by positivity)]
  simp only [mul_sum (range k)]; rw [sum_comm]
  simp only [sum_sub_distrib, X, ht_perm _ b, sum_const, card_range, nsmul_eq_mul] at s l n ⊢; linarith

theorem IsLiouvilleReduction.rk_inf_pow_le (h : IsLiouvilleReduction φ) (c : S.Countable) {Z : K.Sub ι} (z : Span φ S Z) {Q : L.Sub Unit} (n : Neutral Q) (o : On Sᶜ Q) :
    rk (Z ⊓ (φ Q).pow ι) ≤ rk Q * rk Z := by
  obtain ⟨Δ, p, l⟩ := h
  have e : shadow S (ind (Q.pow ι)) = const (rk Q) := IsShadow.shadowOf_eq <|
    isShadow_congr (d := (const (rk Q)).meanOn) ⟨(isLat_class _).const _, fun _ => le_rfl, fun _ => rfl, (meanOn_top _).symm⟩ (On S).top
      fun X x => by rw [meanOn_ind, inf_comm, rk_inf_pow (On.indep_compl x o), meanOn_const, mul_comm]
  have := sum_shadow_le l c (Neutral.pow (κ := ι) n).1 fun _ => z
  rw [sum_singleton, e, hat, Flag.map_const, meanOn_const, (Neutral.pow n).2, Lax.map_pow, inf_comm] at this
  nlinarith

theorem ht_stack_shadow {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) (c : S.Countable) (c' : R.Countable)
    (d : Disjoint S R) (b : Bdl I) {a : ℝ} (p : 0 < a) :
    Bdl (u.integral ⇑(a • shadow S (ind I))) ∧ ht (u.integral ⇑(a • shadow S (ind I))) ≤ a * ht I := by
  obtain ⟨g, -, r, lim⟩ := exists_tendsto_shadow c c' d I
  set X := fun i => perm (g i) I
  have i {y : GaussianFoundations.Flag (L.Sub ι)} (h : y.In (On Rᶜ ·)) := Label.hasIntegral_flag fun t => o.off (h.smul (isLat_class _) a t)
  have i' (k : ℕ) := i ((in_total (isLat_class _) r k).smul (isLat_class _) (k : ℝ)⁻¹)
  refine bdl_and_height_le_of_tendsto (Z := fun k : ℕ => u.integral ⇑(a • (k : ℝ)⁻¹ • total X k)) (l := atTop) ?_ tendsto_const_nhds (Eventually.frequently ?_)
  · rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (mul_zero a ▸ lim.const_mul a)
    rw [(i' k).dist_eq (i fun t => On.compl (shadow_on (Shadow.lawSupportedIn_ind I) S t) d.symm), w, ← Flag.dist_smul _ _ p.le]
    exact (setIntegral_le_integral (integrates_dist ..).integrable (.of_forall fun _ => dist_nonneg)).trans_eq (integrates_dist ..).eq
  filter_upwards [eventually_gt_atTop 0] with k q
  have bd := in_total (X := X) (isLat_class Bdl) (fun i => (subbundle_perm_iff _).2 b) k
  have s := integrates_total X k ht ht_bot
  simp only [ht_top, ite_self, sub_zero] at s
  have e (t) : (a • (k : ℝ)⁻¹ • total X k) t = total X k (t / (a / k)) := by
    rw [Flag.smul_smul _ p.le (by positivity), Flag.smul_apply _ (by positivity)]; rfl
  have j := s.integrable.comp_div (R := a / k) (by positivity)
  refine (((i' k).congr e).ht_eq n (fun _ => bd _) (w ▸ j.integrableOn)).imp_right fun h => ?_
  rw [h, w]
  grw [setIntegral_le_integral j (.of_forall fun _ => ht_nonneg (bd _)), Measure.integral_comp_div fun t => ht (total X k t), s.eq, smul_eq_mul,
    sum_sorted_le (X := X) (Bdl ·) ht Bdl.sup Bdl.inf ht_sup_add_inf fun i _ => (subbundle_perm_iff _).2 b, abs_of_pos (by positivity)]
  simp only [X, ht_perm _ b, sum_const, card_range, nsmul_eq_mul]; field_simp; rfl

theorem IsLiouvilleReduction.dist_mix_le (h : IsLiouvilleReduction φ) {α : Type*} [Fintype α] {Q : Maass.Partition L α} (n : Q.In Neutral) (o : Q.In (On R))
    {X Y : α → L.Sub Unit} (x : ∀ a, On Rᶜ (X a)) (y : ∀ a, On Rᶜ (Y a)) :
    dist (φ (Q.mix X)) (φ (Q.mix Y)) ≤ ∑ a, rk (Q a) * dist (φ (X a)) (φ (Y a)) := by
  have top (s : Finset α) : (s.sup fun a => φ (Q a)) = φ (s.sup Q) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ e => rw [sup_cons, sup_cons, e, h.sup_eq (n a) (Neutral.finsetSup fun a _ => n a)]
  have e {X : α → L.Sub Unit} (x : ∀ a, On Rᶜ (X a)) : (univ.sup fun a => φ (X a ⊓ Q a)) = φ (Q.mix X) := by
    refine eq_of_le_of_rk_le (Finset.sup_le fun a _ => φ.mono (by simpa using Q.inf_le_mix X a)) ?_
    have := exc_finsetSup_le_sum univ (fun a => φ (Q a)) fun a => φ (X a ⊓ Q a)
    have l (a) : φ (X a ⊓ Q a) ≤ φ (Q a) := φ.mono inf_le_right
    simp only [top, Q.sup_eq, excess_of_ge₂ (l _), Lax.map_top, excess_of_ge₂ le_top, Spec.rk_eq, sum_sub_distrib, Q.sum_rk,
      (o.off (x _) _).rk_inf, rk_top, Nat.card_unique, Nat.cast_one, mul_comm (rk (X _))] at this
    rw [Spec.rk_eq, Q.rk_mix fun a => o.off (x a)]; linarith
  rw [← e x, ← e y]
  refine (dist_finsetSup ..).trans (sum_le_sum fun a _ => ?_)
  obtain ⟨S, l, c, s⟩ := On.exists_countable_family (X := fun b => cond b (X a) (Y a)) (S := Rᶜ) (by simp [x, y])
  have k := h.rk_inf_pow_le c (Class.sup _ (span_of_on (s true)) (span_of_on (s false))) (n a) (On.mono (o a) (Set.subset_compl_comm.1 l))
  have : rk (φ (X a ⊓ Q a) ⊔ φ (Y a ⊓ Q a)) ≤ rk (Q a) * rk (φ (X a) ⊔ φ (Y a)) :=
    (rk_mono (sup_le ((φ.inf_le ..).trans (inf_le_inf le_sup_left (by simp))) ((φ.inf_le ..).trans (inf_le_inf le_sup_right (by simp))))).trans k
  simp only [rk_sup_eq_dist, Spec.rk_eq, (o.off (x _) _).rk_inf, (o.off (y _) _).rk_inf] at this; linarith

theorem IsLiouvilleReduction.dist_sum_le (h : IsLiouvilleReduction φ) {u : Label L ℝ} (n : u.In Neutral) (o : u.In (On R)) {C C' : SimpleFunc ℝ (L.Sub Unit)}
    (x : ∀ t, On Rᶜ (C t)) (x' : ∀ t, On Rᶜ (C' t)) : dist (φ (u.sum C)) (φ (u.sum C')) ≤ ∫ t, dist (φ (C t)) (φ (C' t)) ∂u.law := by
  obtain ⟨α, _, f, s, m, e⟩ : ∃ (α : Type) (_ : Fintype α) (f : ℝ → α) (s : α → ℝ), (∀ a, MeasurableSet (f ⁻¹' {a})) ∧
      ∀ t, C (s (f t)) = C t ∧ C' (s (f t)) = C' t := by
    choose s e using fun p : (C.pair C').range => SimpleFunc.mem_range.1 p.2
    refine ⟨(C.pair C').range, inferInstance, fun t => ⟨_, SimpleFunc.mem_range_self _ t⟩, s, fun p => ?_,
      fun t => Prod.ext_iff.1 (e ⟨_, SimpleFunc.mem_range_self _ t⟩)⟩
    simpa only [Set.preimage, Set.mem_singleton_iff, Subtype.ext_iff] using (C.pair C').measurableSet_fiber p
  rw [← (Label.hasIntegral_mix f m fun p => o.off (x (s p))).unique (Label.hasIntegral_sum (o.off <| x ·)) (e · |>.1),
    ← (Label.hasIntegral_mix f m fun p => o.off (x' (s p))).unique (Label.hasIntegral_sum (o.off <| x' ·)) (e · |>.2)]
  refine (h.dist_mix_le n.partition o.partition (fun _ => x _) fun _ => x' _).trans_eq ?_
  let : MeasurableSpace α := ⊤
  have m' := measurable_to_countable' m
  simpa [e, integral_fintype, map_measureReal_apply m', u.rk_eq (m _)] using
    integral_map (μ := u.law) m'.aemeasurable (f := fun p => dist (φ (C (s p))) (φ (C' (s p)))) .of_discrete

theorem IsLiouvilleReduction.dist_integral_le (h : IsLiouvilleReduction φ) {u : Label L ℝ} (n : u.In Neutral) (o : u.In (On R)) {A A' : ℝ → L.Sub Unit} {X X'}
    (i : u.HasIntegral A X) (i' : u.HasIntegral A' X') (x : ∀ t, On Rᶜ (A t)) (x' : ∀ t, On Rᶜ (A' t)) :
    dist (φ X) (φ X') ≤ ∫ t, dist (φ (A t)) (φ (A' t)) ∂u.law := by
  obtain ⟨C, -, l, s, r⟩ := i.exists_seq
  obtain ⟨C', -, l', s', r'⟩ := i'.exists_seq
  have c {Y : ℕ → L.Sub Unit} {Z} (l : Tendsto Y atTop (𝓝 Z)) : Tendsto (φ <| Y ·) atTop (𝓝 (φ Z)) := (φ.continuous.tendsto _).comp l
  have m (C : SimpleFunc ℝ (L.Sub Unit)) : StronglyMeasurable (φ <| C ·) := φ.continuous.comp_stronglyMeasurable C.stronglyMeasurable
  refine le_of_tendsto_of_tendsto' ((c s).dist (c s')) (tendsto_integral_of_dominated_convergence (μ := u.law) (fun _ => 1)
    (fun k => ((m (C k)).dist (m (C' k))).aestronglyMeasurable) (integrable_const _) (fun k => .of_forall fun t => ?_)
    (.of_forall fun t => (c (l t)).dist (c (l' t)))) fun k => ?_
  · rw [Real.norm_of_nonneg dist_nonneg, dist_eq_rk]; exact (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)
  · exact h.dist_sum_le n o (fun t => (r k t).elim fun a e => e ▸ x a) fun t => (r' k t).elim fun a e => e ▸ x' a

end RankTwoForms.Planes.Shadow
