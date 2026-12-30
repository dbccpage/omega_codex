import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.LevelIntegralsChernoff
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.StepDivisors

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} {ν : ℝ → ℝ}

variable (S) in
theorem Stairs.exists_opposite_of_balanced (hν : IsBalancedDivisor ν) (pos : 0 < deg ν) {ι ρ : ℝ} (hι : 0 < ι)
    (le : ι ≤ 1 / 2) (e : ρ = (1 - ι * log 2) / deg ν) :
    ∃ u₀, ∃ o ∈ S.cone, IsOpposite (S.thin ι u₀) o ∧
      StepHtLE o (ι ^ 3 / 2 * (ρ * (wt ν + ι ^ 4) + 20 * ρ ^ 2 * ι + ι)) ∧
      ∀ m a b s : ℝ, 0 < m → a < b → s • block a b ≤ ν → m ≤ ρ * (s - ι ^ 4) → 0 ≤ ⟪o, S.stairs m a b⟫ := by
  obtain ⟨θ, step, nonneg, hfold, near, -, hwt, hQ⟩ := hν.exists_step (pow_pos hι 4)
  have hρ : 0 ≤ ρ := e ▸ div_nonneg (by nlinarith [log_two_lt_d9]) pos.le
  obtain ⟨u₀, o, mem, opp, ht, acute⟩ := S.exists_opposite
    (H := ι ^ 3 / 2 * (ρ * (wt ν + ι ^ 4) + 20 * ρ ^ 2 * ι + ι)) hι le (step.smul ρ) (smul_nonneg hρ nonneg)
    (fun u => by rw [fold_smul, hfold, e]; field_simp) (by
      rw [wt_smul, Q_smul]
      linear_combination ι ^ 3 / 2 * ρ * (abs_le.1 hwt).2 + 10 * ρ ^ 2 * hQ + 1 / 2 * pow_pos hι 4)
  refine ⟨u₀, o, mem, opp, ht, fun m a b s hm ab under small => acute m a b hm ab fun u => ?_⟩
  have := under u
  simp only [Pi.smul_apply, smul_eq_mul, block_apply] at this ⊢
  split_ifs at this ⊢
  · linear_combination small + ρ * this + ρ * (abs_le.1 (near u)).1
  · simpa using mul_nonneg hρ (nonneg u)

namespace Span

variable (T : Span S)

theorem exists_opposites (hν : IsBalancedDivisor ν) (pos : 0 < deg ν) :
    ∃ (u₀ : ℕ → ℝ) (o : ℕ → RealFiltration G.Sub), (∀ n, o n ∈ S.cone) ∧
      (∀ n, IsOpposite (T.c n • S.thin (T.ι n) (u₀ n)) (o n)) ∧
      (∀ w > wt ν, ∀ᶠ n in atTop, StepHtLE (o n) (T.c n * (T.ι n ^ 3 / 2 * (w / deg ν)))) ∧
      ∀ m a b s : ℝ, 0 < m → a < b → s • block a b ≤ ν → m < s / deg ν →
        ∀ᶠ n in atTop, 0 ≤ ⟪S.stairs m a b, o n⟫ := by
  choose u₀ o mem opp ht acute using fun n => S.exists_opposite_of_balanced hν pos (T.ι_pos n) (T.ι_le n) rfl
  refine ⟨u₀, fun n => T.c n • o n, fun n => S.isSubcone.smul_mem _ _ (mem n), fun n => (opp n).smul _,
    fun w hw => ?_, fun m a b s hm ab under lt => ?_⟩
  · have lim : Tendsto (fun ι : ℝ => (1 - ι * log 2) / deg ν * (wt ν + ι ^ 4) +
        20 * ((1 - ι * log 2) / deg ν) ^ 2 * ι + ι) (𝓝 0) (𝓝 (wt ν / deg ν)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    filter_upwards [(lim.comp T.tendsto_ι).eventually_le_const (div_lt_div_of_pos_right hw pos)] with n hn
    have := T.ι_pos n
    exact ((ht n).mono (mul_le_mul_of_nonneg_left hn (by positivity))).smul _
  · have lim : Tendsto (fun ι : ℝ => (1 - ι * log 2) / deg ν * (s - ι ^ 4)) (𝓝 0) (𝓝 (s / deg ν)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    filter_upwards [(lim.comp T.tendsto_ι).eventually_const_le lt] with n hn
    rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_comm]
    exact mul_nonneg (T.c n).2 (acute n m a b s hm ab under hn)

theorem factors_pos (n : ℕ) : 0 < T.κ n ∧ (0 : ℝ) < (T.F n).card ∧ (0 : ℝ) < T.c n := by
  have pos := one_pos.trans_le (T.one_le_κ n)
  refine ⟨pos, (Nat.cast_nonneg _).lt_of_ne' fun h => ?_, (T.c n).coe_nonneg.lt_of_ne' fun h => ?_⟩ <;>
    simp [T.κ_eq, h] at pos

theorem tendsto_sq_div_card : Tendsto (fun n => T.κ n ^ 2 / (T.F n).card) atTop atTop :=
  tendsto_atTop_mono (fun n => mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (T.ι_pos n).le (by linarith [T.ι_le n]))) T.growth

theorem exists_deviation : ∃ q : ℕ → ℝ, (∀ᶠ n in atTop, 1 ≤ q n) ∧
    (∀ n, (T.F n).card * (T.c n ^ 2 * T.ι n ^ 4 / 3) ≤ 2 * q n ^ 2) ∧
    Tendsto (fun n => q n / (T.κ n ^ 2 / (T.F n).card)) atTop (𝓝 0) := by
  refine ⟨fun n => √(T.κ n ^ 2 / (T.F n).card) / T.ι n, ?_, fun n => ?_,
    (tendsto_sqrt_atTop.comp T.growth).inv_tendsto_atTop.congr fun n => ?_⟩
  · filter_upwards [T.tendsto_sq_div_card.eventually_ge_atTop 1] with n hn
    exact (one_le_div (T.ι_pos n)).2 (by linarith [T.ι_le n, one_le_sqrt.2 hn])
  · obtain ⟨_, _, _⟩ := T.factors_pos n
    have := T.ι_pos n
    rw [div_pow, sq_sqrt (by positivity), T.κ_eq]
    field_simp
    norm_num
  · rw [Pi.inv_apply, Function.comp_apply, sqrt_mul (by positivity), sqrt_sq (T.ι_pos n).le, div_right_comm,
      sqrt_div_self, mul_inv]
    rfl

theorem tendsto_relVal_opposite {F' : ℕ → Finset ℕ} {o : ℕ → RealFiltration G.Sub} {x : RealFiltration G.Sub}
    {τ : ℕ → ℝ} {t : ℝ} (sub : ∀ n, F' n ⊆ T.F n) (ho : ∀ n, o n ∈ S.cone)
    (norm : ∀ n, ‖o n‖ ^ 2 = T.c n ^ 2 * T.ι n ^ 4 / 3) (hx : x ∈ S.cone) (le : ‖x‖ ≤ 1)
    (acute : ∀ᶠ n in atTop, 0 ≤ ⟪x, o n⟫) (ht : 0 < t)
    (hτ : Tendsto (fun n => τ n / (T.κ n ^ 2 / (T.F n).card)) atTop (𝓝 0)) :
    Tendsto (fun n => relVal (T.span n ⊓ G.tensor.left ((G.copySum (F' n) fun _ => x).step (t * T.κ n)))
      (G.tensor.left ((G.copySum (F' n) fun _ => o n).step (τ n - (F' n).card * (T.c n ^ 2 * T.ι n ^ 4 / 3)))) /
        val (T.span n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le
    (div_nonneg (relVal_nonneg ..) (T.val_span_pos n).le), fun ε pos => ?_⟩
  obtain ⟨e, he, e₁, e₂⟩ : ∃ e > 0, e ≤ ε / 2 ∧ e ≤ t ^ 2 / 8 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have lim := tendsto_exp_neg_atTop_nhds_zero.comp
    (T.tendsto_sq_div_card.const_mul_atTop (show 0 < t ^ 2 / 4 by positivity))
  filter_upwards [T.relVal_inf_le e he, acute, hτ.eventually_le_const (show 0 < t ^ 2 / 8 by positivity),
    lim.eventually_lt_const (half_pos pos)] with n density acute hτ small
  obtain ⟨_, _, _⟩ := T.factors_pos n
  rw [div_le_iff₀ (by positivity)] at hτ
  rw [div_lt_iff₀ (T.val_span_pos n)]
  refine (density _ (sub n) _ _ (G.filtOn_copySum subset_rfl _ _) (G.filtOn_copySum subset_rfl _ _)).trans_lt
    (mul_lt_mul_of_pos_right ?_ (T.val_span_pos n))
  refine (add_lt_add_of_le_of_lt e₁ (lt_of_le_of_lt ?_ small)).trans_eq (add_halves ε)
  refine (mul_le_mul_of_nonneg_left (relVal_step_step_le (S.jointlyGaussian_copySum (fun _ _ => hx) fun _ _ => ho n)
    (r := t * T.κ n / (T.F n).card) (by positivity) _ _) (exp_pos _).le).trans ?_
  rw [← exp_add, Function.comp_apply, exp_le_exp, S.norm_copySum_sq fun _ _ => hx, S.norm_copySum_sq fun _ _ => ho n,
    S.inner_copySum fun _ _ => hx]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.inter_self, norm]
  have var : (F' n).card * ‖x‖ ^ 2 ≤ (T.F n).card :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (EuclideanCone.norm_nonneg x) le)).trans
      (Nat.cast_le.2 (Finset.card_le_card (sub n)))
  have cancel : (t * T.κ n / (T.F n).card) ^ 2 * (T.F n).card = t ^ 2 * (T.κ n ^ 2 / (T.F n).card) := by field_simp
  linear_combination hτ + T.κ n ^ 2 / (T.F n).card * e₂ + (t * T.κ n / (T.F n).card) ^ 2 / 2 * var + 1 / 2 * cancel +
    t * T.κ n / (T.F n).card * (F' n).card * acute

end Span

end FontaineMazurTheory.FirstCurve
