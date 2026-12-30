import Gln.GaussianModel.QuaternionForms.ValuedField.Law.LargeNumbers
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Fraction

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

namespace Valued.LengthLaw

theorem ell_add_le (h : pole a ≠ ∞) (k : pole b ≠ ∞) (m : HasMean (a * b)) : ell a + ell b ≤ mean (a * b) := by
  refine EReal.add_le_of_forall_lt fun x p y q => ?_
  obtain ⟨s, p', p⟩ := EReal.exists_between_coe_real p
  obtain ⟨r, q', q⟩ := EReal.exists_between_coe_real q
  refine (add_le_add p'.le q'.le).trans (EReal.coe_le_coe (x := s + r) (not_lt.1 fun l => ?_))
  have := le_of_tendsto_of_tendsto' (tendsto_rks_isPow_one (isPow_tensorPower default · _) m l)
    ((tendsto_rks_isPow_zero (isPow_tensorPower default · a) h p).add (tendsto_rks_isPow_zero (isPow_tensorPower default · b) k q))
    fun n => by rw [map_mul, mul_add]; apply rks_mul_le
  linarith

theorem ell_le_add (h : HasMean a) (k : HasMean b) (m : pole (a * b) ≠ ∞) : ell (a * b) ≤ (mean a + mean b : ℝ) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun u l => EReal.coe_le_coe (not_lt.1 fun w => ?_)
  obtain ⟨s, p, q⟩ := exists_between (lt_sub_iff_add_lt.2 w)
  have := le_of_tendsto_of_tendsto' ((tendsto_rks_isPow_one (isPow_tensorPower default · a) h p).add
    (tendsto_rks_isPow_one (isPow_tensorPower default · b) k (lt_sub_comm.1 q))) ((tendsto_rks_isPow_zero (isPow_tensorPower default · _) m l).const_add 1)
    fun n => (rks_sylvester ..).trans (by rw [map_mul, ← mul_add, add_sub_cancel])
  linarith

theorem ell_ne_bot (h : pole a ≠ ∞) : ell a ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (sub_poleAt_le h 0)

theorem ell_mul_of_pole (h : pole a ≠ ∞) (k : pole b ≠ ∞) (m : pole (a * b) ≠ ∞) : ell (a * b) = ell a + ell b := by
  have c {a : E} (h : pole a ≠ ∞) : ell a = ⊤ ∨ HasMean a := (em _).imp (ell_eq_top h).2 (⟨·, h⟩)
  apply le_antisymm
  · rcases c h with x | x
    · simp [x, ell_ne_bot k]
    rcases c k with y | y
    · simp [y, ell_ne_bot h]
    simpa [x.ell_eq, y.ell_eq] using ell_le_add x y m
  · exact (c m).elim (· ▸ le_top) fun x => x.ell_eq ▸ ell_add_le h k x

end Valued.LengthLaw

theorem len_mul (h : 0 ≤ v a) (k : 0 ≤ v b) : len (a * b) = len a + len b := by
  have m := v_mul_nonneg h k
  have := ell_mul_of_pole (pole_ne_top (s := 0) h) (pole_ne_top (s := 0) k) (pole_ne_top (s := 0) m)
  rw [ell_eq_len h, ell_eq_len k, ell_eq_len m] at this
  exact_mod_cast this

theorem len_pow (h : 0 ≤ v a) (n : ℕ) : len (a ^ n) = n * len a := by
  induction n with
  | zero => simp
  | succ n i => simp [pow_succ, len_mul ((integers E).pow_mem h n) h, i, add_mul]

theorem Valued.LengthLaw.pole_le_len_add (h : 0 ≤ v b) (a : E) : pole a ≤ len b + pole (b * a) := by
  obtain ⟨d, k, e, m, -⟩ := exists_denom (b * a)
  rw [← e, add_comm, ← len_mul k h]
  refine (eq_or_ne (len (d * b)) ∞).elim (· ▸ le_top) fun f => ?_
  have u := isUnit_of_len f
  have := pole_mul_int m (Ring.inverse (d * b))
  rwa [← mul_assoc d, Ring.inverse_mul_cancel_left _ _ u, pole_inverse u] at this

theorem pole_add_le (a b : E) : pole (a + b) ≤ pole a + pole b := by
  obtain ⟨d, k, e, m, -⟩ := exists_denom a
  grw [pole_le_len_add k, e, add_comm a, mul_add, pole_add_int m, pole_int_mul k]

theorem pole_sub_le (a b : E) : pole (a - b) ≤ pole a + pole b := by simpa [sub_eq_add_neg] using pole_add_le a (-b)

theorem pole_mul_le (a b : E) : pole (a * b) ≤ pole a + pole b := by
  obtain ⟨d, k, e, m, -⟩ := exists_denom a
  grw [pole_le_len_add k, e, ← mul_assoc, pole_int_mul m]

theorem ell_mul (h : pole a ≠ ∞) (k : pole b ≠ ∞) : ell (a * b) = ell a + ell b :=
  ell_mul_of_pole h k (ne_top_of_le_ne_top (by finiteness) (pole_mul_le a b))

theorem len_mul_le (a b : E) : len (a * b) ≤ len a + len b := by
  refine (eq_or_ne (len a + len b) ∞).elim (· ▸ le_top) fun f => ?_
  obtain ⟨c, i⟩ := (isUnit_of_len (ENNReal.add_ne_top.1 f).1).exists_right_inv
  obtain ⟨d, j⟩ := (isUnit_of_len (ENNReal.add_ne_top.1 f).2).exists_right_inv
  grw [len_eq_pole i, len_eq_pole j, len_eq_pole (b := d * c) (by rw [mul_assoc, ← mul_assoc b, j, one_mul, i]), pole_mul_le, add_comm]

theorem HasMean.mul (h : HasMean a) (k : HasMean b) : HasMean (a * b) :=
  ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.len, k.len⟩) (len_mul_le a b),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.pole, k.pole⟩) (pole_mul_le a b)⟩

theorem mean_mul (h : HasMean a) (k : HasMean b) : mean (a * b) = mean a + mean b := by
  exact_mod_cast h.ell_eq ▸ k.ell_eq ▸ (h.mul k).ell_eq ▸ ell_mul h.pole k.pole

theorem len_mul_add_pole (a b : E) : len (a * b) + pole a + pole b = pole (a * b) + len a + len b := by
  by_cases m : HasMean a ∧ HasMean b
  · have e := mean_mul m.1 m.2
    obtain ⟨_, _⟩ := m.1.mul m.2
    obtain ⟨⟨_, _⟩, _, _⟩ := m
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, mean] at e ⊢
    linarith
  trans ∞
  · contrapose! m
    simp only [ENNReal.add_ne_top] at m
    obtain ⟨⟨l, h⟩, k⟩ := m
    rw [Ne, ← ell_eq_top (ne_top_of_le_ne_top (by finiteness) (pole_mul_le a b)), ell_mul h k] at l
    exact ⟨⟨fun e => l (by simp [(ell_eq_top h).2 e, ell_ne_bot k]), h⟩, fun e => l (by simp [(ell_eq_top k).2 e, ell_ne_bot h]), k⟩
  · symm; contrapose! m
    simp only [ENNReal.add_ne_top] at m
    obtain ⟨⟨l, h⟩, k⟩ := m
    have x := pole_mul_le (a * b) (Ring.inverse b)
    have y := pole_mul_le (Ring.inverse a) (a * b)
    rw [Ring.mul_inverse_cancel_right _ _ (isUnit_of_len k), pole_inverse (isUnit_of_len k)] at x
    rw [Ring.inverse_mul_cancel_left _ _ (isUnit_of_len h), pole_inverse (isUnit_of_len h)] at y
    exact ⟨⟨h, ne_top_of_le_ne_top (by finiteness) x⟩, k, ne_top_of_le_ne_top (by finiteness) y⟩

theorem len_conj (u : IsUnit e) (c : e * a = b * e) (h : 0 ≤ v a) (k : 0 ≤ v b) (m : HasMean e) : len a = len b := by
  have := ell_mul m.pole (pole_ne_top (s := 0) h)
  rw [c, ell_mul (pole_ne_top (s := 0) k) m.pole, m.ell_eq, ell_eq_len h, ell_eq_len k, add_comm] at this
  exact_mod_cast (EReal.addLECancellable_coe _).inj.1 this.symm

theorem poleAt_add_le (s : ℝ) (a b : E) : poleAt s (a + b) ≤ poleAt s a + poleAt s b := le_of_forall_ofReal fun ε p => by
  obtain ⟨t, w⟩ := exists_within E (lt_add_of_pos_right (-s) p)
  have h x : pole (t * x) ≤ poleAt s x := by simpa [pole_eq_poleAt] using poleAt_mul_le_of_left w.le 0 x
  grw [poleAt_le_mul_left w s (a + b), add_neg_cancel, ← pole_eq_poleAt, mul_add, pole_add_le, h, h]
  exact le_self_add

theorem poleAt_sub_le (s : ℝ) (a b : E) : poleAt s (a - b) ≤ poleAt s a + poleAt s b := by simpa [sub_eq_add_neg] using poleAt_add_le s a (-b)

theorem poleAt_sum_le (s : ℝ) (S : Finset ι) (f : ι → E) : poleAt s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, poleAt s (f i) :=
  Finset.le_sum_of_subadditive _ poleAt_zero.le (poleAt_add_le s) S f

theorem poleAt_mul_le (s r : ℝ) (a b : E) : poleAt (s + r) (a * b) ≤ poleAt s a + poleAt r b := le_of_forall_ofReal fun ε p => by
  obtain ⟨t, w⟩ := exists_within E (lt_add_of_pos_right (-s) p)
  obtain ⟨u, x, h⟩ := exists_within_apart E (lt_add_of_pos_right (-r) p) a
  grw [poleAt_le_mul_left x (s + r), add_neg_cancel_right, h.comm.left_comm, poleAt_le_mul_left w s (a * _), add_neg_cancel, ← pole_eq_poleAt,
    ← mul_assoc, pole_mul_le, pole_eq_poleAt, pole_eq_poleAt, poleAt_mul_le_of_left w.le, poleAt_mul_le_of_left x.le]
  simp

theorem add_le_lenTo_mul (h : 0 ≤ v a) (k : 0 ≤ v b) (p : 0 ≤ s) (q : 0 ≤ r) : lenTo s a + lenTo r b ≤ lenTo (s + r) (a * b) := by
  have := poleAt_mul_le s r a b
  have x := sub_nonneg.2 (lenTo_le p a)
  have y := sub_nonneg.2 (lenTo_le q b)
  rw [poleAt_eq_sub_lenTo h, poleAt_eq_sub_lenTo k, poleAt_eq_sub_lenTo (v_mul_nonneg h k), ← ENNReal.ofReal_add x y,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg x y)] at this
  linarith

theorem lenTo_mul_le (h : 0 ≤ v a) (k : 0 ≤ v b) (s : ℝ) : lenTo s (a * b) ≤ lenTo s a + lenTo s b := by
  rcases le_total s 0 with q | q
  · simp [lenTo_of_nonpos q]
  rw [← ENNReal.ofReal_le_ofReal_iff (by simp [add_nonneg]), ENNReal.ofReal_add (by simp) (by simp)]
  refine le_of_forall_ofReal fun ε p => ?_
  obtain ⟨c, x, x'⟩ := exists_len_le a s p
  obtain ⟨d, y, y'⟩ := exists_len_le b s p
  have m := le_v_add h (le_v_of_le x q)
  grw [← lenTo_add_of_le_v (x.trans (v_le_mul_right k c)), ← add_mul, ← lenTo_add_of_le_v (y.trans (v_le_mul_left m d)), ← mul_add,
    lenTo_le_len s (_ * _), len_mul m (le_v_add k (le_v_of_le y q)), x', y', ENNReal.ofReal_add_le, ENNReal.ofReal_add_le]
  exact le_of_eq (by ring)

theorem IsPow.len_eq (p : IsPow a n b) (h : 0 ≤ v a) : len b = n * len a := by
  induction p with
  | zero => simp
  | succ g p _ i => simp [len_mul (b := g • a) (p.v_nonneg h) (by simpa), i, add_mul]

theorem IsPow.hasMean (p : IsPow a n b) (h : HasMean a) : HasMean b ∧ mean b = n * mean a := by
  induction p with
  | zero => simp [within_one.hasMean]
  | succ g _ _ i =>
    have k : HasMean (g • a) := ⟨by simpa using h.len, by simpa using h.pole⟩
    simp [i.1.mul k, mean_mul i.1 k, i.2, add_mul]

theorem IsPow.poleAt_le (p : IsPow a n b) (s : ℝ) : poleAt (n * s) b ≤ n * poleAt s a := by
  induction p with
  | zero => simp [← pole_eq_poleAt]
  | succ g _ _ i => push_cast; grw [add_one_mul, add_one_mul, poleAt_mul_le, i, poleAt_smul]

theorem IsPow.mul_le_lenTo (p : IsPow a n b) (h : 0 ≤ v a) (s : ℝ) : n * lenTo s a ≤ lenTo (n * s) b := by
  rcases le_total s 0 with q | q
  · simp [lenTo_of_nonpos q]
  induction p with
  | zero => simp
  | succ g p _ i => push_cast; grw [add_one_mul, add_one_mul, ← add_le_lenTo_mul (p.v_nonneg h) (by simpa) (by positivity) q, i, lenTo_smul]

section
variable {b : ℕ → E} (p : ∀ n, IsPow a n (b n))
include p

theorem tendsto_lenTo_isPow (h : 0 ≤ v a) (s : ℝ) :
    Tendsto (fun n : ℕ => lenTo (n * s) (b n) / n) atTop (𝓝 (min (len a) (.ofReal s)).toReal) := by
  rcases le_total s 0 with q | q
  · simp [ENNReal.ofReal_of_nonpos q, lenTo_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) q)]
  have f : min (len a) (.ofReal s) ≠ ∞ := by simp
  refine tendsto_order.2 ⟨fun x l => ?_, fun x l => ?_⟩
  · obtain ⟨r, o, k⟩ := ((eventually_ge_atTop 0).and
      (((ENNReal.tendsto_toReal f).comp ((tendsto_lenTo a).min tendsto_const_nhds)).eventually_const_lt l)).exists
    rw [comp_apply, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (by simpa)] at k
    filter_upwards [(tendsto_sqrt_div r).eventually_lt_const (sub_pos.2 k), eventually_gt_atTop 0] with n w z
    rw [div_lt_iff₀ (by positivity)] at w
    rw [lt_div_iff₀ (by positivity)]
    linarith [(p n).le_lenTo h o (n * s), mul_min_of_nonneg (lenTo r a) s n.cast_nonneg]
  · filter_upwards [eventually_gt_atTop 0] with n z
    refine lt_of_le_of_lt ((ENNReal.ofReal_le_iff_le_toReal f).1 (le_min ?_ (ENNReal.ofReal_le_ofReal ?_))) l
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
      exact ENNReal.div_le_of_le_mul' ((p n).len_eq h ▸ lenTo_le_len ..)
    · exact (div_le_iff₀' (by positivity)).2 (lenTo_le (by positivity) _)

end

end QuaternionForms
