import Gln.GaussianModel.Foundations.Integers.Interpolation.InterpolationLemma

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Filter Topology MeasureTheory Sheaf Places Integers.Interpolation
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {J J' : L.Place → ℝ} {X S : L.Sub Unit} {Ω : Set L.Place}
  {a s m τ γ γ' π : ℝ}

structure Gains (c : Curve L Z) (X : L.Sub Unit) (s : ℝ) (J : L.Place → ℝ) (γ : ℝ) : Prop where
  integrable : Integrable J
  out {η} : 0 < η → ∃ G : L.Sheaf Unit, c.CurveSheaves G ∧ sheafCorank G ≤ η ∧ lenMod J G ≤ s * (∫ v, J v) + η ∧
    ∀ H ≤ sheaf X, height (H ⊓ G) ≤ height H + rk X * (∫ v, J v) - γ + η

theorem Gains.zero (l : γ ≤ 0) : Gains c X s 0 γ := ⟨integrable_zero .., fun p => ⟨⊤, by simp [p.le]; intros; linarith⟩⟩

theorem Gains.add (h : Gains c X s J γ) (h' : Gains c X s J' γ') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) : Gains c X s (J + J') (γ + γ') := by
  refine ⟨h.1.add h'.1, fun p => ?_⟩
  obtain ⟨G, m, k, l, e⟩ := h.out (half_pos p)
  obtain ⟨G', m', k', l', e'⟩ := h'.out (half_pos p)
  have sum (F : L.Sheaf Unit) : lenMod (J + J') F = lenMod J F + lenMod J' F :=
    (integral_congr_ae (d.mono fun v z => by rcases z with z | z <;> simp [z])).trans (integral_add (integrable_lenTo F h.1) (integrable_lenTo F h'.1))
  rw [integral_add' h.1 h'.1]
  refine ⟨G ⊓ G', c.CurveSheaves.inf m m', by linarith [cork_sup_add_cork_inf G G', sheafCorank_nonneg (G ⊔ G')], ?_, fun H x => ?_⟩
  · linarith [sum (G ⊓ G'), lenMod_mono h.1 (inf_le_left : G ⊓ G' ≤ _), lenMod_mono h'.1 (inf_le_right : G ⊓ G' ≤ _)]
  · rw [← inf_assoc]; linarith [e H x, e' (H ⊓ G) (inf_le_left.trans x)]

theorem eventually_gains (b : Bdl X) (i : Integrable J) (p : 0 ≤ J) (reg : ∀ h > (0 : ℝ), c.Regular (h • J)) (k : c.C S) (r : rk S ≤ s)
    (m : MeasurableSet Ω) (near : ∀ v ∈ Ω, J v ≠ 0 → a ≤ rk (val v X ⊓ val v S)) (l : γ < a * ∫ v in Ω, J v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • J) (h * γ) := by
  have n := c.C.neutral k
  have : ∫ v, J v * rk (image v (sheaf X ⊔ sheaf S)) ≤ ∫ v, (rk X + rk S) * J v - a * Ω.indicator J v := by
    refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (p v) (rk_nonneg _)) ((i.const_mul _).sub ((i.indicator m).const_mul _)) (.of_forall fun v => ?_)
    have : a * Ω.indicator J v ≤ rk (val v X ⊓ val v S) * J v := by
      by_cases o : Ω.indicator J v = 0
      · simpa [o] using mul_nonneg (rk_nonneg _) (p v)
      obtain ⟨u, u'⟩ := Set.indicator_apply_ne_zero.1 o
      simpa [u] using mul_le_mul_of_nonneg_right (near v u u') (p v)
    have e := rk_sup_add_inf (val v X) (val v S)
    simp only [image_sup, image_sheaf, b, n.1, Spec.rk_eq] at e ⊢; linear_combination this + J v * e
  rw [integral_sub (i.const_mul _) ((i.indicator m).const_mul _), integral_const_mul, integral_const_mul, integral_indicator m] at this
  filter_upwards [self_mem_nhdsWithin, (tendsto_lenMod_div i (.of_forall p) _).eventually_le_const (this.trans_lt (sub_lt_sub_left l _))] with h (o : 0 < h) thin
  refine ⟨i.smul h, fun {η} z => ?_⟩
  obtain ⟨I, auxiliaryTransform, t⟩ := reg h o
  have lim : Tendsto (fun n => defect (h • J) (I n)) atTop (𝓝 0) := by
    simpa [defect, sheafCorank] using (t.height.sub ((t.cork.const_sub 1).mul_const (∫ v, (h • J) v))).add t.lenMod
  obtain ⟨j, h1, h2, h3⟩ := ((t.cork.eventually_le_const z).and ((t.lenMod.eventually_le_const z).and (lim.eventually_le_const z))).exists
  refine ⟨sheaf S ⊔ I j, c.CurveSheaves.sup (Constants.sheaves_const k) (auxiliaryTransform j), (sheafCorank_anti le_sup_right).trans h1, ?_, fun H x => ?_⟩
  · linarith [lenMod_sup_le t.1 (sheaf S) (I j), lenMod_sheaf t.2 n.1, mul_le_mul_of_nonneg_right r (integral_nonneg_of_ae t.2)]
  have := defect_inf_le (B := 0) (integrable_zero ..) t.1 t.1 (smul_nonneg o.le p) le_sup_right n (I j) x
  have e (F : L.Sheaf Unit) : defect 0 F = height F := by simp [defect]
  have thin : lenMod (h • J) _ ≤ _ := (div_le_iff₀ o).1 thin
  rw [lenMod_sheaf t.2 n.1, e, e] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this ⊢
  linarith

theorem Gains.le (h : Gains c X s J γ) (x : Bdl X) {b : ℝ} (hb : ∫ v, J v = b) (pos : 0 < b) (t : 0 ≤ τ)
    (bound : ∀ U, c.Reg U → rk (U ⊓ X) ≤ τ * rk U + m) : γ ≤ ht X + (τ * s + m) * b := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (1 + b + 2 * τ)
  obtain ⟨G, auxiliaryTransform, k, l, cost⟩ := h.out p
  have all {δ} (d : 0 ≤ δ) (n : ℕ) : ∀ H ≤ sheaf X ⊓ G, ∃ F ≤ G,
      n * δ * rk (sat H) - height H ≤ τ * ((n + 1) * δ * rk (sat F) - height F) + m * (n * δ) := by
    induction n with
    | zero => exact fun H _ => ⟨⊥, bot_le, by simpa [defect] using defect_nonneg (B := 0) (integrable_zero ..) H⟩
    | succ n ih =>
      intro H h
      obtain ⟨U, reg, le, best⟩ : ∃ U, c.Reg (sat U) ∧ U ≤ G ∧ ∀ F ≤ G,
          (n + 1) * δ * (rk (sat F) - rk (sat (F ⊓ U))) ≤ height F - height (F ⊓ U) ∧
          height U - height (F ⊓ U) ≤ (n + 1) * δ * (rk (sat U) - rk (sat (F ⊓ U))) := by
        have le := Step_le (bot_le (a := G)) (-((n + 1) * δ))
        refine ⟨_, Constants.regular_sat (images_Step (fun s y y' => Constants.regular_step s y y' _) bot_le (by simp) auxiliaryTransform), le, fun F f => ?_⟩
        have above := above_Step (bot_le (a := G)) (-((n + 1) * δ)) (F ⊓ _) bot_le inf_le_right
        have below := below_Step (bot_le (a := G)) (-((n + 1) * δ)) (F ⊔ _) le_sup_right (sup_le f le)
        generalize Step ⊥ G _ = U at *
        simp only [Hom.map_sup, Hom.map_inf] at above below ⊢
        exact ⟨by linear_combination below + height_sup_add_inf F U - (n + 1) * δ * rk_sup_add_inf (sat F) (sat U), by linarith⟩
      obtain ⟨F, f, ih⟩ := ih (H ⊓ U) (inf_le_left.trans h)
      have : rk (sat (H ⊓ U)) ≤ rk (sat U ⊓ X) := rk_mono (by simpa only [Hom.map_inf, sat_sheaf x] using sat.mono (show H ⊓ U ≤ U ⊓ sheaf X by order))
      refine ⟨U, le, ?_⟩
      push_cast; linear_combination ih + (best H (h.trans inf_le_right)).1 + τ * ((best F f).1 + (best F f).2) + δ * (this + bound _ reg)
  obtain ⟨n, large⟩ := exists_nat_gt (b / η)
  have n0 := (div_pos pos p).trans large
  obtain ⟨F, f, main⟩ := all (div_pos pos n0).le n _ le_rfl
  rw [add_mul, one_mul, mul_div_cancel₀ _ n0.ne'] at main
  have up : (b + b / n) * rk (sat F) - height F ≤ s * b + 2 * η := by
    have := defect_nonneg h.1 F
    rw [defect] at this; rw [hb] at this l
    linarith [lenMod_mono h.1 f, mul_le_mul_of_nonneg_left (rk_le_one (sat F)) (div_pos pos n0).le, (div_lt_comm₀ p n0).1 large]
  have near : rk X - η ≤ rk (sat (sheaf X ⊓ G)) := by
    rw [Hom.map_inf, sat_sheaf x]; linarith [sheafCorank_unit G, rk_sup_add_inf X (sat G), rk_le_one (X ⊔ sat G)]
  replace cost := cost _ le_rfl
  rw [hb, height_sheaf x] at cost
  linear_combination main + τ * up + b * near + cost + small.le

variable [MovingDivisors c] [Graphs c]
open Set

theorem eventually_gains_graph {y : c.Point} (f : y.Fine) (b : Bdl X) {S : Z → L.Sub Unit} (cont : Continuous S) (k : ∀ σ, c.C (S σ) ∧ rk (S σ) ≤ s)
    (m : MeasurableSet Ω) {δ : ℝ} (d : 0 < δ) (near : ∀ v ∈ Ω, ∀ σ, y.Pure v σ → exc (val v X) (val v (S σ)) ≤ rk X - a - δ) {φ} (p : IsProfile φ) :
    ∀ γ < a * ∫ v in Ω, y.graph φ v, ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • y.graph φ) (h * γ) := by
  let P (φ : Z → ℝ) := ∀ γ < a * ∫ v in Ω, y.graph φ v, ∀ᶠ h : ℝ in 𝓝[>] 0, Gains c X s (h • y.graph φ) (h * γ)
  refine (p.compact.induction_on (p := fun K => ∃ E ⊇ K, MeasurableSet E ∧ ∀ φ, IsProfile φ → φ.support ⊆ E → P φ) ?_ ?_ ?_ fun σ _ => ?_).elim
    fun E h => h.2.2 φ p ((subset_tsupport φ).trans h.1)
  · refine ⟨∅, le_rfl, .empty, fun φ _ l γ g => eventually_nhdsWithin_of_forall fun h o => ?_⟩
    simp [Function.support_eq_empty_iff.1 (subset_empty_iff.1 l)] at g ⊢
    exact .zero (mul_neg_of_pos_of_neg o g).le
  · exact fun _ _ l ⟨E, k, h⟩ => ⟨E, l.trans k, h⟩
  · rintro _ _ ⟨E, l, m, h⟩ ⟨E', l', m', h'⟩
    refine ⟨E ∪ E', union_subset_union l l', m.union m', fun φ p l γ g => ?_⟩
    rw [← indicator_self_add_compl E φ, y.graph_add, integral_add' (f.integrable_graph (p.indicator m).2).integrableOn
      (f.integrable_graph (p.indicator m.compl).2).integrableOn, mul_add, ← sub_lt_iff_lt_add] at g
    obtain ⟨γ', g, g'⟩ := exists_between g
    filter_upwards [h _ (p.indicator m) support_indicator_subset γ' g',
      h' _ (p.indicator m.compl) (by rw [support_indicator]; grind) _ (sub_lt_comm.1 g)] with t h h'
    simpa only [← smul_add, ← y.graph_add, indicator_self_add_compl, ← mul_add, add_sub_cancel] using
      h.add h' (.of_forall fun v => by by_cases a : y.offset v ∈ E <;> simp [Curve.Point.graph, a])
  have o := (Metric.isOpen_ball (x := S σ) (ε := δ)).preimage cont
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds (by simpa)), _, le_rfl, o.measurableSet, fun φ p l γ => ?_⟩
  refine eventually_gains b (f.integrable_graph p.2) (y.graph_nonneg p) (fun h o => y.graph_smul h ▸ f.regular (p.smul o.le)) (k σ).1 (k σ).2 m fun v a n => ?_
  obtain ⟨u, n⟩ := mul_ne_zero_iff.1 n
  linarith [near v a _ (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' u)), excess_triangle₄ (val v X) (val v (S (y.offset v))) (val v (S σ)), (val v).rk_eq X,
    ((val v).excess_spec_le ..).trans (excess_le_dist₂ (S (y.offset v)) (S σ)), Metric.mem_ball.1 (mem_preimage.1 (l n)), excess_eq_rank_sub_rank_inf₂ (val v X) (val v (S σ))]

theorem interpolate_mean [PurePlaces c] (h : ∃ᶠ y in c.generic, Takes y X s (rk X - a) π) (a0 : 0 < a) (t0 : 0 ≤ τ)
    (bound : ∀ U, c.Reg U → rk (U ⊓ X) ≤ τ * rk U + m) : π * a ≤ τ * s + m := by
  by_contra! no
  obtain ⟨η, e, small, no⟩ : ∃ η > 0, η < a / 2 ∧ τ * s + m + 3 * η < π * (a - 2 * η) :=
    ((eventually_lt_nhds (half_pos a0)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨γ, eq⟩ : ∃ γ, γ = τ * s + m + 2 * η := ⟨_, rfl⟩
  obtain ⟨t, pos, h⟩ : ∃ t > (0 : ℝ), ∃ᶠ y in c.generic, ∃ J, Gains c X' s J (γ * ∫ v, J v) ∧ t ≤ ∫ v, J v ∧ c.Regular J ∧ ∀ v, J v ≠ 0 → y.Near v := by
    refine exists_frequently ((h.and_eventually c.fine).mono fun y ⟨⟨φ, Ω, p, pos, meas, share, S, cont, k, near⟩, f⟩ => ?_)
    obtain ⟨h, gains, o : 0 < h⟩ := ((eventually_gains_graph (a := a - 2 * η) f b cont k meas e (fun v a σ u => by
      linarith [near v a σ u, excess_triangle₄ (val v X') (val v X) (val v (S σ)), (val v).excess_spec_le X' X, excess_swap₂ X X', excess_le_dist₂ X X'])
      p (γ * ∫ σ, φ σ) (by nlinarith)).and self_mem_nhdsWithin).exists
    have sum : ∫ v, (h • y.graph φ) v = h * ∫ σ, φ σ := by simp [integral_const_mul, f.integral_graph p.2.1]
    filter_upwards [Ioo_mem_nhdsGT (mul_pos o pos)] with t l
    exact ⟨h • y.graph φ, by rwa [sum, mul_left_comm], sum ▸ l.2.le, y.graph_smul h ▸ f.regular (p.smul o.le), fun v n =>
      (y.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul (right_ne_zero_of_mul n)))).near⟩
  have many (n : ℕ) : ∃ J, Gains c X' s J (γ * ∫ v, J v) ∧ n • t ≤ ∫ v, J v ∧ ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
    induction n with
    | zero => exact ⟨0, .zero (by simp), by simp⟩
    | succ n ih =>
      obtain ⟨J, k, l, far⟩ := ih
      obtain ⟨y, ⟨J', k', l', reg, near⟩, d⟩ := (h.and_eventually far).exists
      refine ⟨J + J', ?_⟩
      rw [integral_add' k.1 k'.1, succ_nsmul, mul_add]
      refine ⟨k.add k' (d.mono fun v d => or_iff_not_imp_right.2 (d ∘ near v)), by linarith, ?_⟩
      filter_upwards [far, c.regular_near reg] with y a a'
      filter_upwards [a, a'] with v a a' n using by simp [a n, a' n]
  obtain ⟨n, l⟩ := exists_lt_nsmul pos (ht X' / η)
  obtain ⟨J, k, l', -⟩ := many n
  have := k.le (m := m + η) b rfl ((div_nonneg (Degrees.ht_nonneg b) e.le).trans_lt (l.trans_le l')) t0 fun U u => by
    linarith [bound U u, rk_le_rk_add_excess (U ⊓ X') (U ⊓ X), excess_inf_inf U X' U X, excess_self₃ U, excess_le_dist₂ X' X, dist_comm X X']
  rw [eq] at this; linarith [(div_lt_iff₀ e).1 (l.trans_le l')]

end GaussianFoundations.Motives.Recurrence
