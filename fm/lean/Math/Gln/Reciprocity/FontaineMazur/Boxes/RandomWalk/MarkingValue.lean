import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Average

noncomputable section

open Finset Real Filter Topology FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {Ω : Type} [Finite Ω] [Nonempty Ω] {W : FrobeniusSetting Γ} {c Λ b A ε : ℝ}

theorem cone_abs_norm_sub_le {X : Type*} [CatZeroCone X] (x y : X) : |‖x‖ - ‖y‖| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem cone_dist_le_two_mul {X : Type*} [CatZeroCone X] {x y : X} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) :
    dist x y ≤ 2 * A := by
  have : dist x y ≤ ‖x‖ + ‖y‖ := dist_triangle_right x y 0
  linarith

namespace FrobModel

variable (S : FrobModel Γ) {z : ℝ → Γ → S.Point Ω}

theorem norm_centre_le_four_mul (bound : ∀ u g, ‖z u g‖ ≤ A) (hb : 0 < b) {X : ℝ} (hX : 0 < X) (γ : Γ) :
    ‖S.centre z b X γ‖ ≤ 4 * A :=
  ((S.isBarycentre_centre z hb hX γ).norm_le fun _ _ _ => bound ..).trans (mul_le_mul_of_nonneg_right
    (Window.weight_le_four le_rfl hX) ((EuclideanCone.norm_nonneg _).trans (bound 0 1)))

theorem isBarycentre_indicator (z : ℝ → Γ → S.Point Ω) (hb : 0 < b) {y : ℝ} (γ : Γ) {s : Finset ℕ}
    (prime : ∀ p ∈ s, p.Prime) (le : window 1 (exp y) ⊆ s) : S.IsBarycentre s (b * exp y)
      (fun p v => (Set.Ico 0 1).indicator z (log p - y) (γ⁻¹ * S.frob v)) (S.centre z b (exp y) γ) := by
  have h := S.isBarycentre_centre z hb (exp_pos y) γ
  have eq (x) : S.gain (window 1 (exp y)) (b * exp y) (fun p v => z (log p - log (exp y)) (γ⁻¹ * S.frob v)) x =
      S.gain s (b * exp y) (fun p v => (Set.Ico 0 1).indicator z (log p - y) (γ⁻¹ * S.frob v)) x := by
    have mem {p} (hp : p ∈ s) : log p - y ∈ Set.Ico 0 1 ↔ p ∈ window 1 (exp y) := by
      simp [mem_window_exp, prime p hp, sub_lt_iff_lt_add']
    refine sum_subset_zero_on_sdiff le (fun p hp => ?_) fun p hp => ?_
    · simp [Set.indicator_of_notMem ((mem (mem_sdiff.1 hp).1).not.2 (mem_sdiff.1 hp).2)]
    · simp [Set.indicator_of_mem ((mem (le hp)).2 hp)]
  exact ⟨h.pos, prime, fun hy => eq _ ▸ h.gain_le hy, eq _ ▸ h.height⟩

theorem exists_norm_centre_sub_le {level : Subgroup Γ} (h : IsMarking S.toPoints level c Λ z)
    (bound : ∀ u g, ‖z u g‖ ≤ A) (hb : 0 < b) (pos : 0 < ε) : ∃ w > 0, ∀ᶠ y in atTop,
      ∀ y' ∈ Set.Ico y (y + w), ∀ γ, |‖S.centre z b (exp y) γ‖ - ‖S.centre z b (exp y') γ‖| ≤ ε := by
  classical
  have hA := (EuclideanCone.norm_nonneg _).trans (bound 0 1)
  have hΛ : 0 ≤ Λ := by linarith [h.two_le, h.le]
  obtain ⟨J₀, -, cont⟩ := h.continuous
  set J := insert 0 (insert 1 J₀) with hJ
  obtain ⟨w, ⟨w_lt, small, total⟩, w_pos⟩ : ∃ w : ℝ, (w < 1 ∧ Λ * w < (ε / 24) ^ 4 ∧
      16 * A * (exp w - 1) + #J * (2 * w * (2 * A)) < ε / 2) ∧ 0 < w := by
    refine (Eventually.and (f := 𝓝[>] 0) (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin).exists
    exact (eventually_lt_nhds one_pos).and (.and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; positivity))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)))
  refine ⟨w, w_pos, ?_⟩
  filter_upwards [(eventually_all_finset J).2 fun t _ => ((tendsto_weight_window_exp w_pos.le).comp
    (tendsto_atTop_add_const_right _ t tendsto_id)).eventually (eventually_le_nhds (by linarith : w < 2 * w))]
    with y light y' ⟨le, lt⟩ γ
  set x := (Set.Ico 0 1).indicator z with hx
  have bound' (u g) : ‖x u g‖ ≤ A := by
    rw [hx, Set.indicator_apply]
    split_ifs
    exacts [bound u g, by simpa]
  have bary {y₁} (h₁ : y ≤ y₁) (h₂ : y₁ < y + w) := S.isBarycentre_indicator z hb (y := y₁) γ
    (s := window 2 (exp y)) (fun p hp => (mem_window.1 hp).1) fun p hp => by
      rw [mem_window_exp] at hp ⊢
      exact ⟨hp.1, by linarith, by linarith⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = exp (y' - y) - 1 := ⟨⟨_, by simpa⟩, rfl⟩
  have a_le : (a : ℝ) ≤ exp w - 1 := by rw [ha]; gcongr; linarith
  have move (x : S.Point Ω) : dist x ((1 + a) • x) = a * ‖x‖ := by
    rw [← smul_coneAdd_smul, one_smul, dist_self_coneAdd, EuclideanCone.norm_smul]
  have second := (bary le lt).smul (a := 1 + a) (by positivity)
  rw [show b * exp y' / ((1 + a : ℝ≥0) : ℝ) = b * exp y by simp [ha, exp_sub, field]] at second
  have step {p} (hp : p ∈ window 2 (exp y)) (g) : dist (x (log p - y) g) (x (log p - y') g) ≤
      ε / 24 + ∑ t ∈ J, if p ∈ window w (exp (y + t)) then 2 * A else 0 := by
    have nonneg (t) (_ : t ∈ J) : 0 ≤ if p ∈ window w (exp (y + t)) then 2 * A else 0 := by positivity
    by_cases! jump : ∃ t ∈ J, t ∈ Set.Icc (log p - y') (log p - y)
    · obtain ⟨t, ht, h₁, h₂⟩ := jump
      grw [← single_le_sum nonneg ht, if_pos (mem_window_exp.2 ⟨(mem_window.1 hp).1, by linarith, by linarith⟩),
        cone_dist_le_two_mul (bound' ..) (bound' ..)]
      linarith
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg nonneg)
    simp only [hJ, forall_mem_insert] at jump
    have same : log p - y ∈ Set.Ico 0 1 ↔ log p - y' ∈ Set.Ico 0 1 := by
      have h₀ := jump.1
      have h₁ := jump.2.1
      clear * - h₀ h₁ le
      grind
    by_cases mem : log p - y ∈ Set.Ico 0 1
    · rw [hx, Set.indicator_of_mem mem, Set.indicator_of_mem (same.1 mem), dist_comm]
      refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
      grw [cont _ _ (same.1 mem).1 (by linarith) mem.2 jump.2.2, ← small]
      gcongr
      linarith
    · rw [hx, Set.indicator_of_notMem mem, Set.indicator_of_notMem (same.not.1 mem), dist_self]
      positivity
  have near := ((bary le_rfl (by linarith)).dist_le second).trans (S.integral_mono (g := fun p _ =>
    (ε / 24 + a * A) + ∑ t ∈ J, if p ∈ window w (exp (y + t)) then 2 * A else 0) fun p hp v => by
      grw [dist_triangle _ (x (log p - y') (γ⁻¹ * S.frob v)), step hp, move, bound']
      linarith)
  have jumps (t) (ht : t ∈ J) : (S.integral (window 2 (exp y)) fun p _ =>
      if p ∈ window w (exp (y + t)) then 2 * A else 0) ≤ 2 * w * (2 * A) := by
    simp only [S.integral_of_primes, mul_ite, mul_zero, sum_ite_mem, ← sum_mul]
    exact mul_le_mul_of_nonneg_right ((Window.weight_mono inter_subset_right).trans (light t ht)) (by positivity)
  rw [S.integral_add, S.integral_const, S.integral_sum] at near
  grw [sum_le_sum jumps, weight_window_exp_le zero_le_two, sum_const, nsmul_eq_mul] at near
  grw [cone_abs_norm_sub_le, dist_triangle_right _ _ ((1 + a) • S.centre z b (exp y') γ), near, move,
    S.norm_centre_le_four_mul bound hb (exp_pos _), a_le]
  linarith

end FrobModel

namespace FrobeniusSetting.Stage

variable (S : W.Stage) {z : ℝ → Γ → S.Point Ω}

theorem eventually_abs_integral_sub_le [Fintype (Γ ⧸ S.level)] {w : ℝ} (hw : 0 ≤ w) (A : ℝ) (pos : 0 < ε) :
    ∀ᶠ X in atTop, ∀ f : Γ ⧸ S.level → ℝ, (∀ g, |f g| ≤ A) →
      |S.integral (window w X) (fun _ v => f (S.frob v)) - w / S.level.index * ∑ g, f g| ≤ ε := by
  classical
  obtain ⟨Λ, two, small⟩ := ((eventually_ge_atTop (2 : ℝ)).and (((tendsto_inv_atTop_zero.mul_const A).const_mul
    (Fintype.card (Γ ⧸ S.level) : ℝ)).eventually (eventually_le_nhds (b := ε) (by simpa)))).exists
  filter_upwards [eventually_ge_atTop (Λ ^ W.chebotarev S.level)] with X hX f hf
  have split (φ : Γ) : f φ = ∑ g : Γ ⧸ S.level, (if g.out⁻¹ * φ ∈ S.level then 1 else 0) * f g := by
    simp [← QuotientGroup.eq]
  simp only [split (S.frob _), S.integral_sum, S.integral_mul_const, mul_sum, ← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => Λ⁻¹ * A) fun g _ => ?_).trans (by simpa))
  rw [abs_mul]
  exact mul_le_mul (S.equidistributed S.level le_rfl _ two hX hw) (hf g) (abs_nonneg _) (by positivity)

theorem norm_centre_le_add (h : IsMarking S.toPoints S.level c Λ z) (bound : ∀ u g, ‖z u g‖ ≤ A) (hb : 0 < b)
    {X X' : ℝ} (hX : Λ ^ W.exponent ≤ X) (hX' : Λ ^ W.exponent ≤ X') (γ γ' : Γ) :
    ‖S.centre z b X γ‖ ≤ ‖S.centre z b X' γ'‖ + 3 * Λ⁻¹ := by
  have := Fintype.ofFinite (Γ ⧸ S.level)
  have hc : 0 < c := by linarith [h.two_le]
  have hΛ : 0 < Λ := hc.trans_le h.le
  obtain ⟨w, w_pos, slow⟩ := S.exists_norm_centre_sub_le h bound hb (ε := Λ⁻¹ / 8) (by positivity)
  set F : ℝ → Γ ⧸ S.level → ℝ := fun y g => ‖S.centre z b (exp y) g.out‖ with hF
  have F_mk (y) (g : Γ) : F y g = ‖S.centre z b (exp y) g‖ := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul S.level g
    obtain ⟨H, -, le, -, inv⟩ := h.invariant
    simp only [hF, hk, FrobModel.centre, mul_inv_rev, mul_assoc, inv _ (le (inv_mem k.2))]
  have key {X} (hX : Λ ^ W.exponent ≤ X) (γ : Γ) : ∀ᶠ y in atTop,
      |w * ‖S.centre z b X γ‖ - w / S.level.index * ∑ g, F y g| ≤ w * (3 / 2 * Λ⁻¹) := by
    have X_pos : 0 < X := (pow_pos hΛ _).trans_le hX
    have shift : Tendsto (fun y => y - log X) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have lim := (tendsto_weight_window_exp w_pos.le).comp shift
    have unit : 0 < w * Λ⁻¹ := by positivity
    filter_upwards [slow, (tendsto_exp_atTop.comp shift).eventually
      ((S.eventually_abs_integral_sub_le w_pos.le (4 * A) (ε := w * Λ⁻¹ / 8) (by positivity)).and
        ((eventually_all_finset W.bad).2 fun q _ => eventually_gt_atTop (q : ℝ))),
      (lim.mul_const (9 / 8 * Λ⁻¹)).eventually (eventually_le_nhds (b := w * (5 / 4 * Λ⁻¹)) (by linarith)),
      Metric.tendsto_nhds.1 (lim.mul_const ‖S.centre z b X γ‖) (w * Λ⁻¹ / 8) (by positivity)]
      with y slow ⟨mean, good⟩ h₁ h₂
    have h₃ := mean (fun g => F y (g * γ)) fun g => by
      rw [abs_of_nonneg (EuclideanCone.norm_nonneg _)]
      exact S.norm_centre_le_four_mul bound hb (exp_pos _) _
    rw [Fintype.sum_equiv (Equiv.mulRight (γ : Γ ⧸ S.level)) (fun g => F y (g * γ)) (F y) fun _ => rfl] at h₃
    have h₄ : |S.integral (window w (exp (y - log X))) fun _ v => ‖S.centre z b X γ‖ - F y (S.frob v * γ)| ≤
        weight (window w (exp (y - log X))) * (9 / 8 * Λ⁻¹) := by
      rw [weight, sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => ?_)
      obtain ⟨prime, q₁, q₂⟩ := mem_window_exp.1 hq
      rw [abs_mul, abs_of_nonneg (Primes.weight_nonneg q)]
      refine mul_le_mul_of_nonneg_left ?_ (Primes.weight_nonneg q)
      have cong := S.congruent h hb hX (δ := b * X / c ^ W.exponent) (by positivity) (le_of_eq (by field_simp))
        prime (fun bad => (good q bad).not_ge (mem_window.1 hq).2.1) 1 fun _ => γ
      refine (abs_expect_le ..).trans (le_trans ?_ ((add_le_add cong (le_refl (Λ⁻¹ / 8))).trans_eq (by ring)))
      rw [← Fintype.expect_const (ι := S.Place q) (Λ⁻¹ / 8), ← expect_add_distrib]
      refine expect_le_expect fun v _ => ?_
      have := slow (log q + log X) ⟨by linarith, by linarith⟩ (S.frob v * γ)
      rw [exp_add, exp_log X_pos, exp_log (mod_cast prime.pos), abs_sub_comm] at this
      dsimp only
      rw [← QuotientGroup.mk_mul, F_mk, pow_one, pow_one]
      exact (abs_sub_le ..).trans (add_le_add (Points.Pairing.abs_norm_sub_le_pairingDist ..) this)
    rw [S.integral_sub, S.integral_const] at h₄
    simp only [Function.comp, Real.dist_eq, abs_lt, abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith
  obtain ⟨y, h₁, h₂⟩ := ((key hX γ).and (key hX' γ')).exists
  rw [abs_le] at h₁ h₂
  exact le_of_mul_le_mul_left (by linarith) w_pos

end FrobeniusSetting.Stage

end FontaineMazurTheory.Boxes
