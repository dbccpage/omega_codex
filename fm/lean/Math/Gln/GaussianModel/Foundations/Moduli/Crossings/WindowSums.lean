import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.ExceptionalPrimes

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology MeasureTheory Real Asymptotics Finset
open scoped ContDiff
variable {w w' e : ℕ → ℝ} {f : ℝ → ℝ} {δ x K : ℝ} {n : ℕ}

structure Test (δ : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg (τ) : 0 ≤ f τ
  pos : 0 < f 0
  near {τ} : f τ ≠ 0 → τ ∈ Set.Icc (-δ) δ

def window (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, w n * f (log n - x)

def Plenty (w : ℕ → ℝ) : Prop := ∀ δ > 0, ∃ f K, Test δ f ∧ ∀ᶠ x in atTop, exp x * ∫ τ, exp τ * f τ ≤ window w f x + K * exp (x / 2)

def below (x : ℝ) : Finset ℕ := Ioc 0 ⌊exp x⌋₊

def HasSqrtPartialSums (w : ℕ → ℝ) : Prop := ∃ K, ∀ᶠ x in atTop, ∑ n ∈ below x, w n ≤ K * exp (x / 2)

theorem mem_below : n ∈ below x ↔ 0 < n ∧ log n ≤ x :=
  mem_Ioc.trans (and_congr_right fun p => by rw [Nat.le_floor_iff (exp_nonneg x), log_le_iff_le_exp (by positivity)])

theorem below_mono : Monotone below := fun _ _ l _ m => mem_below.2 ((mem_below.1 m).imp_right l.trans')

namespace Test
variable (h : Test δ f)
include h

theorem compact : HasCompactSupport f := .of_support_subset_isCompact isCompact_Icc fun _ => h.near

theorem exists_le : ∃ M > 0, ∀ τ, f τ ≤ M :=
  (h.compact.exists_bound_of_continuous h.smooth.continuous).imp fun _ k => ⟨h.pos.trans_le (le_of_abs_le (k 0)), fun _ => le_of_abs_le (k _)⟩

theorem integral_pos : 0 < ∫ τ, exp τ * f τ :=
  (continuous_exp.mul h.smooth.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) h.compact.mul_left
    (fun _ => mul_nonneg (exp_nonneg _) (h.nonneg _)) (by simp [h.pos.ne'])

theorem hasSum (z : w 0 = 0 ∨ δ < x) : HasSum (fun n : ℕ => w n * f (log n - x)) (∑ n ∈ below (x + δ), w n * f (log n - x)) :=
  hasSum_sum_of_ne_finset_zero fun n => not_imp_comm.1 fun k => by
    obtain ⟨a, b⟩ := h.near (right_ne_zero_of_mul k)
    refine mem_below.2 ⟨Nat.pos_of_ne_zero ?_, by linarith⟩
    rintro rfl
    exact (z.resolve_left (left_ne_zero_of_mul k)).not_ge (by simpa using a)

theorem window_eq (l : δ < x) (w) : window w f x = ∑ n ∈ below (x + δ), w n * f (log n - x) := (h.hasSum (.inr l)).tsum_eq

theorem hasSqrtPartialSums_of_window_le (p : ∀ n, 0 ≤ w n) (le : ∀ᶠ x in atTop, window w f x ≤ K * exp (x / 2)) : HasSqrtPartialSums w := by
  obtain ⟨η, η₀, low⟩ := (nhds_basis_Icc_pos 0).eventually_iff.1 (h.smooth.continuous.continuousAt.eventually_const_le (half_lt_self h.pos))
  obtain ⟨a, le⟩ := eventually_atTop.1 (le.and (eventually_gt_atTop δ))
  have f₀ := h.pos
  have step {x} (l : a ≤ x) : ∑ n ∈ below x \ below (x - η), w n ≤ |K| / (f 0 / 2) * exp (x / 2) := by
    grw [div_mul_eq_mul_div, le_div_iff₀ (half_pos f₀), ← le_abs_self K, ← (le x l).1, h.window_eq (le x l).2, sum_mul]
    refine (sum_le_sum fun n m => ?_).trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (below_mono (le_add_of_nonneg_right (h.near f₀.ne').2)))
      fun n _ _ => mul_nonneg (p n) (h.nonneg _))
    simp only [Finset.mem_sdiff, mem_below, not_and, not_le] at m
    exact mul_le_mul_of_nonneg_left (low ⟨by linarith [m.2 m.1.1], by linarith⟩) (p n)
  have : 0 < 1 - exp (-(η / 2)) := by simpa
  refine ⟨∑ n ∈ below a, w n + |K| / (f 0 / 2) / (1 - exp (-(η / 2))), (eventually_ge_atTop 0).mono fun x x₀ => ?_⟩
  grw [add_mul, ← le_mul_of_one_le_right (sum_nonneg fun n _ => p n) (one_le_exp (div_nonneg x₀ zero_le_two))]
  obtain ⟨k, far⟩ := Archimedean.arch (x - a) η₀
  have start {x} (l : x ≤ a) := sum_le_sum_of_subset_of_nonneg (below_mono l) fun n _ _ => p n
  clear x₀
  induction k generalizing x with
  | zero => exact le_add_of_le_of_nonneg (start (by simpa using far)) (by positivity)
  | succ k ih =>
    obtain l | l := le_total x a
    · exact le_add_of_le_of_nonneg (start l) (by positivity)
    grw [← sum_sdiff (below_mono (sub_le_self x η₀.le)), step l, ih (x - η) (by rw [succ_nsmul] at far; linarith), sub_div, sub_eq_add_neg (x / 2), exp_add]
    exact le_of_eq (by field_simp; ring)

end Test

theorem HasSqrtPartialSums.add : HasSqrtPartialSums w → HasSqrtPartialSums w' → HasSqrtPartialSums fun n => w n + w' n
  | ⟨K, h⟩, ⟨K', h'⟩ => ⟨K + K', by filter_upwards [h, h'] with x a b; rw [sum_add_distrib]; linarith⟩

theorem few_log_finset (s : Finset ℕ) : HasSqrtPartialSums fun n => if n ∈ s then log n else 0 :=
  ⟨∑ n ∈ s, log n, (eventually_ge_atTop 0).mono fun x p => (sum_ite_mem ..).trans_le <|
    (sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ => log_natCast_nonneg n).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))⟩

theorem few_log_higher_primePow : HasSqrtPartialSums fun n => if IsPrimePow n ∧ ¬n.Prime then log n else 0 := by
  refine ⟨2 * log 4 + 3, ?_⟩
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 2 (b := 1 / 6) (by norm_num)).bound one_pos, eventually_ge_atTop 1] with x small one
  have sub : {n ∈ below x | IsPrimePow n ∧ ¬n.Prime} ⊆ {p ∈ below (x / 2) | p.Prime}.image (· ^ 2) ∪ image₂ (· ^ ·) (below (x / 3)) (Iic ⌊2 * x⌋₊) := fun n m => by
    simp only [mem_filter, mem_below, isPrimePow_nat_iff] at m
    obtain ⟨⟨-, l⟩, ⟨p, j, hp, j₀, rfl⟩, no⟩ := m
    rw [Nat.cast_pow, log_pow] at l
    have : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast hp.two_le))
    obtain rfl | rfl | big : j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
    · simp [hp] at no
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_below.2 ⟨hp.pos, by push_cast at l; linarith⟩, hp⟩))
    · have : (3 : ℝ) ≤ j := mod_cast big
      exact mem_union_right _ (mem_image₂_of_mem (mem_below.2 ⟨hp.pos, by nlinarith⟩) (mem_Iic.2 (Nat.le_floor (by nlinarith))))
  rw [← sum_filter, ← sum_inter_add_sum_sdiff _ ({p ∈ below (x / 2) | p.Prime}.image (· ^ 2)), add_mul]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ => log_natCast_nonneg n).trans ?_)
    ((sum_le_card_nsmul _ _ x fun n m => (mem_below.1 (mem_filter.1 (mem_sdiff.1 m).1).1).2).trans ?_)
  · rw [sum_image (Nat.pow_left_injective two_ne_zero).injOn, mul_assoc]
    simpa [← mul_sum, Chebyshev.theta, below] using Chebyshev.theta_le_log4_mul_x (exp_nonneg (x / 2))
  · replace small : x ^ 2 ≤ exp (1 / 6 * x) := by simpa using small
    grw [nsmul_eq_mul, card_le_card (sdiff_le_iff.2 sub), card_image₂_le, below, Nat.card_Ioc, Nat.card_Iic]
    push_cast [Nat.sub_zero]
    grw [Nat.floor_le (exp_nonneg _), Nat.floor_le (by positivity), show x / 2 = x / 3 + 1 / 6 * x by ring, exp_add, ← small,
      show 2 * x + 1 ≤ 3 * x by linarith]
    exact le_of_eq (by ring)

theorem few_log_div_prime : HasSqrtPartialSums fun n => if n.Prime then log n / n else 0 :=
  (Zeros.Zeta.mertens_isBigO one_half_pos).bound.imp fun _ h => h.mono fun x h => by
    simpa [← sum_filter, inv_mul_eq_div, Zeros.Zeta.upTo, below] using le_of_abs_le h

theorem HasSqrtPartialSums.count {S : Set ℕ} (h : HasSqrtPartialSums (S.indicator fun n => log n)) :
    (fun x : ℝ => ({n ∈ S | 0 < n ∧ n ≤ x}.ncard : ℝ)) =O[atTop] fun x => √x / log x := by
  classical
  obtain ⟨K, h⟩ := h
  refine .of_bound (4 * (K + 1)) ?_
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [h, eventually_gt_atTop 0] with x h x₀
  have e : {n ∈ S | 0 < n ∧ n ≤ exp x} = ({n ∈ below x | n ∈ S} : Finset ℕ) := by
    ext n; simp [below, Nat.le_floor_iff (exp_nonneg x), and_comm]
  have a : ∑ n ∈ below x, (if n ∈ S then x / 4 else 0) ≤ ∑ n ∈ below x, (S.indicator (fun n => log n) n + if n ∈ below (x / 4) then x / 4 else 0) :=
    sum_le_sum fun n m => by
      simp only [Set.indicator_apply, mem_below, (mem_below.1 m).1, true_and]
      split_ifs <;> linarith [log_natCast_nonneg n]
  rw [sum_add_distrib, ← sum_filter, sum_ite_mem, inter_eq_right.2 (below_mono (by linarith))] at a
  have b : #(below (x / 4)) * (x / 4) ≤ exp (x / 2) := by
    rw [show x / 2 = x / 4 + x / 4 by ring, exp_add]
    gcongr; exacts [by simpa [below] using Nat.floor_le (exp_nonneg _), by linarith [add_one_le_exp (x / 4)]]
  simp only [sum_const, nsmul_eq_mul] at a
  rw [e, Set.ncard_coe_finset, log_exp, ← exp_half, norm_natCast, norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ x₀]
  linarith

namespace Plenty
variable (h : Plenty w)
include h

theorem mono (few : HasSqrtPartialSums e) (p : ∀ n, 0 ≤ e n) (le : ∀ n, w n ≤ w' n + e n) : Plenty w' := fun δ δ₀ => by
  obtain ⟨f, K, t, h⟩ := h δ δ₀
  obtain ⟨M, M₀, top⟩ := t.exists_le
  obtain ⟨C, few⟩ := few
  refine ⟨f, K + C * exp (δ / 2) * M, t, ?_⟩
  filter_upwards [h, eventually_gt_atTop δ, (tendsto_atTop_add_const_right _ δ tendsto_id).eventually few] with x h l few
  have : window w f x ≤ window w' f x + (∑ n ∈ below (x + δ), e n) * M := by
    simp only [t.window_eq l, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun n _ => by nlinarith [le n, p n, top (log n - x), t.nonneg (log n - x)]
  rw [id, add_div, exp_add] at few
  nlinarith

theorem infinite {P : Set ℕ} (k : ∀ n, w n ≠ 0 → ∃ p ∈ P, p.Prime ∧ ∃ j, n = p ^ j) : P.Infinite := fun fin => by
  lift P to Finset ℕ using fin
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt one_half_pos (3 * #P + 2 : ℝ)
  obtain ⟨f, K, t, h⟩ := h δ δ₀
  obtain ⟨a, hit⟩ := eventually_atTop.1 <| show ∀ᶠ x in atTop, ∃ p ∈ P, p.Prime ∧ ∃ j : ℕ, j * log p - x ∈ Set.Icc (-δ) δ by
    filter_upwards [h, ((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_const t.integral_pos).eventually_gt_atTop K] with x h l
    obtain ⟨n, ne⟩ : ∃ n : ℕ, w n * f (log n - x) ≠ 0 := by
      by_contra! z
      rw [window, tsum_congr z, tsum_zero, show exp x = exp (x / 2) * exp (x / 2) by rw [← exp_add, add_halves]] at h
      dsimp at l; nlinarith [exp_pos (x / 2)]
    obtain ⟨p, m, hp, j, rfl⟩ := k n (left_ne_zero_of_mul ne)
    exact ⟨p, m, hp, j, by simpa only [Nat.cast_pow, log_pow] using t.near (right_ne_zero_of_mul ne)⟩
  choose p m hp j lo hi using fun i : ℕ => hit (a + 3 * δ * i) (le_add_of_nonneg_right (by positivity))
  have key {i i'} (l : i < i') (l' : i' ≤ #P) : p i ≠ p i' := fun e => by
    have := lo i; have := hi i; have := lo i'; have := hi i'
    have : (i + 1 : ℝ) ≤ i' := mod_cast l
    have : (i' : ℝ) ≤ #P := mod_cast l'
    have : 1 / 2 ≤ log (p i') := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (hp i').two_le))
    have := i.cast_nonneg (α := ℝ)
    rw [e] at *
    obtain o | o : (j i' : ℝ) ≤ j i ∨ (j i + 1 : ℝ) ≤ j i' := mod_cast le_or_gt (j i') (j i)
    all_goals nlinarith
  obtain ⟨i, l, i', l', ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := Iic #P) (t := P) (by simp) fun i _ => m i
  exact ne.lt_or_gt.elim (key · (mem_Iic.1 l') e) (key · (mem_Iic.1 l) e.symm)

end Plenty

theorem Plenty.hasSqrtPartialSums_primes_diff [Zeros.Riemann] {P : Set ℕ} (h : Plenty (P.indicator fun n => log n)) (sub : P ⊆ {p | p.Prime}) :
    HasSqrtPartialSums (({p | p.Prime} \ P).indicator fun n => log n) := by
  obtain ⟨f, K, t, h⟩ := h 1 one_pos
  obtain ⟨C, le⟩ := (Zeros.Zeta.obeys_zeta.primes t.smooth t.compact).bound
  refine t.hasSqrtPartialSums_of_window_le (K := C + K) (Set.indicator_nonneg fun n _ => log_natCast_nonneg n) ?_
  filter_upwards [h, le, eventually_gt_atTop 1] with x h le l
  simp only [Pi.one_apply, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_exp] at le
  have e : ∑' p : Nat.Primes, log p.1 * f (log p.1 - x) = window ({p : ℕ | p.Prime}.indicator fun n => log n) f x :=
    (_root_.tsum_subtype {p : ℕ | p.Prime} fun n => log n * f (log n - x)).trans (by simp only [Set.indicator_mul_left, window])
  rw [e] at le
  simp only [t.window_eq l, Set.indicator_sdiff sub, Pi.sub_apply, sub_mul, sum_sub_distrib] at h le ⊢
  linarith [(abs_le.1 le).2]

end GaussianFoundations.Moduli.Crossings
