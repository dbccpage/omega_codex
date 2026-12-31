import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.PeriodRing

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {ρ r R u : ℝ} {C : ℝ≥0}
namespace Curve
variable {f g : Curve} {w : Valuation Curve ℝ≥0} {a b : Tilted}

structure Under (ρ : ℝ) (w : Valuation Curve ℝ≥0) : Prop where
  pos : 0 < ρ
  le (f : Curve) : w f ≤ gauss ρ f
theorem under (p : 0 < ρ) : Under ρ (gauss ρ) := ⟨p, fun _ => le_rfl⟩

namespace Under
variable (h : Under ρ w)
include h
theorem field {F} [Field F] (j : F →*₀ Curve) (a) : w (j a) = gauss ρ (j a) := by
  rcases eq_or_ne a 0 with rfl | o
  · simp
  have e (w : Valuation Curve ℝ≥0) : w (j a) * w (j a⁻¹) = 1 := by rw [← map_mul, ← map_mul]; simp [o]
  exact (h.le _).antisymm (le_of_mul_le_mul_right (a := gauss ρ (j a⁻¹)) (by grw [e, ← h.le, e]) (right_ne_zero_of_mul_eq_one (e _)).pos)
theorem teich (a) : w (teich a) = ‖a‖₊ := (h.field ..).trans (gauss_teich a)
theorem scalar (c : ℚ_[ℓ]) : w (algebraMap _ _ c) = ‖c‖₊ ^ ρ := (h.field (algebraMap ℚ_[ℓ] Curve).toMonoidWithZeroHom c).trans (gauss_algebraMap h.pos c)
theorem smul (c : ℚ_[ℓ]) (f) : w (c • f) = ‖c‖₊ ^ ρ * w f := by rw [Algebra.smul_def, map_mul, h.scalar]
theorem zpow (i : ℤ) (f) : w ((ℓ : ℚ_[ℓ]) ^ i • f) = pw (i * ρ) * w f := by rw [h.smul, nnnorm_ell_zpow, negPower_rpow]
theorem ell : w ℓ = pw ρ := by simpa [Nat.cast_smul_eq_nsmul] using h.zpow 1 1
theorem eventually (f) (e : 0 < C) : ∀ᶠ g in 𝓝 f, w (f - g) ≤ C :=
  (Continuous.tendsto' (f := fun g => gauss ρ (f - g)) (by fun_prop) f 0 (by simp)).eventually_le_const e |>.mono fun _ => (h.le _).trans
theorem le_of_tendsto {ι} {l : Filter ι} [l.NeBot] {g : ι → Curve} (t : Tendsto g l (𝓝 f)) (b : ∀ᶠ i in l, w (g i) ≤ C) : w f ≤ C := le_of_eps fun _ e =>
  have ⟨_, a, b⟩ := ((t.eventually (h.eventually f e)).and b).exists
  val_le w _ (le_max_of_le_right a) (le_max_of_le_left b)
end Under

def digits (I : Finset ℤ) (a : ℤ → Tilted) : Curve := ∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • teich (a i)
theorem digits_le (p : 0 < ρ) {I a} : gauss ρ (digits I a) ≤ C ↔ ∀ i ∈ I, pw (i * ρ) * ‖a i‖₊ ≤ C := by rw [← pre_sum_le p, ← gauss_of]; simp [digits]
theorem exists_digits {P : Curve → Prop} (h : ∀ᶠ g in 𝓝 f, P g) : ∃ I a, P (digits I a) := by
  obtain ⟨x, h⟩ := dense_of.mem_nhds h.eventually_nhds
  have e (n : ℕ) : 0 < pw 1 ^ n * 1 := by simp
  have t := geometric (powNeg_lt_one_iff.2 one_pos) 1
  choose I a l using fun n => Formal.exists_digits (NNReal.coe_pos.2 (e n)) (e n) x
  suffices Tendsto (fun n => digits (I n) (a n)) atTop (𝓝 (of x)) from ⟨_, _, (this.eventually h).exists.choose_spec⟩
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero.2 fun ρ p => tendsto_const_nhds.squeeze' t (by simp) ?_)
  filter_upwards [(NNReal.tendsto_coe.2 t).eventually_le_const p] with n k
  rw [Valuation.map_sub_swap]; simpa [← gauss_of, digits] using l n ρ _ k (digitExpansion_fit_of_pos p)

theorem schwarz (p : 0 < r) (a : r ≤ ρ) (b : ρ ≤ R) (k : ℤ) (f) :
    gauss ρ f ≤ max (pw (k * (ρ - r)) * gauss r f) (pw ((1 - k) * (R - ρ)) * gauss R f) := by
  by_contra! h
  obtain ⟨I, c, h⟩ := exists_digits (f := f) (ContinuousAt.eventually_lt (g := gauss ρ)
    (f := fun f => max (pw (k * (ρ - r)) * gauss r f) (pw ((1 - k) * (R - ρ)) * gauss R f)) (by fun_prop) (by fun_prop) h)
  refine h.not_ge ((digits_le (by linarith)).2 fun i m => ?_)
  rcases le_or_gt k i with l | l
  · grw [← le_max_left, ← (digits_le p).1 le_rfl i m, ← mul_assoc, ← pw_add]; gcongr ?_ * _
    rify at l; rw [negPower_le_negPower]; nlinarith
  · grw [← le_max_right, ← (digits_le (ρ := R) (by linarith)).1 le_rfl i m, ← mul_assoc, ← pw_add]; gcongr ?_ * _
    rw [← Int.add_one_le_iff] at l; rify at l; rw [negPower_le_negPower]; nlinarith
theorem maximum (p : 0 < r) (a : r ≤ ρ) (b : ρ ≤ R) (f) : gauss ρ f ≤ max (gauss r f) (gauss R f) :=
  (schwarz p a b 0 f).trans (max_le_max (by simp) (mul_le_of_le_one_left' (by simpa)))

theorem _root_.SteinbergForms.Leaf.gauss_eq_zero (p : 0 < ρ) {f} : gauss ρ f = 0 ↔ f = 0 := by
  refine ⟨fun h => eq_zero fun r q => ?_, fun h => by simp [h]⟩
  rcases lt_trichotomy ρ r with l | rfl | l
  · refine le_zero_iff.1 (ge_of_tendsto' (geometric (powNeg_lt_one_iff.2 (sub_pos.2 l)) (gauss (2 * r - ρ) f)) fun n => ?_)
    grw [schwarz p l.le (R := 2 * r - ρ) (by linarith) (1 - n), h, mul_zero, negPower_pow]
    exact max_le (by simp) (le_of_eq (by push_cast; ring_nf))
  · exact h
  · refine le_zero_iff.1 (ge_of_tendsto' (geometric (powNeg_lt_one_iff.2 (half_pos q)) (gauss (r / 2) f)) fun n => ?_)
    grw [schwarz (half_pos q) (by linarith) l.le n, h, mul_zero, negPower_pow]
    exact max_le (le_of_eq (by push_cast; ring_nf)) (by simp)
instance instNontrivial : Nontrivial Curve := ⟨0, 1, fun h => by simpa using congr(gauss 1 $h)⟩
instance instIsDomain : IsDomain Curve :=
  have : NoZeroDivisors Curve := ⟨by simp [← gauss_eq_zero one_pos]⟩
  NoZeroDivisors.to_isDomain _
instance instCharZero : CharZero Curve := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] _).injective

theorem exists_teich (p : 0 < r) (o : 0 ≤ u) (e : 0 < C) (h : gauss r f ≤ C) (k : gauss (r + 2 * u) f ≤ C) :
    ∃ a, ‖a‖₊ ≤ C ∧ gauss (r + u) (f - teich a) ≤ pw u * C := by
  have q : 0 < r + u := by linarith
  have s : 0 < r + 2 * u := by linarith
  obtain ⟨I, a, x, y, z⟩ := exists_digits (f := f) (((under p).eventually f e).and (((under s).eventually f e).and ((under q).eventually f (mul_pos (negPower_pos u) e))))
  have x := Valuation.map_sub_le _ h x
  have y := Valuation.map_sub_le _ k y
  rw [sub_sub_cancel, digits_le ‹_›] at x y
  have : gauss (r + u) (digits (I.erase 0) a) ≤ pw u * C := (digits_le q).2 fun i m => by
    obtain ⟨n, m⟩ := Finset.mem_erase.1 m
    obtain l | l : 1 ≤ i ∨ i ≤ -1 := by omega
    · grw [← x i m, ← mul_assoc, ← pw_add]; gcongr ?_ * _; rify at l; rw [negPower_le_negPower]; nlinarith
    · grw [← y i m, ← mul_assoc, ← pw_add]; gcongr ?_ * _; rify at l; rw [negPower_le_negPower]; nlinarith
  by_cases m : 0 ∈ I
  · exact ⟨a 0, by simpa using x 0 m, val_trans _ _ z (by simpa [digits, m] using this)⟩
  · exact ⟨0, by simp, val_trans _ _ z (by simpa [m] using this)⟩

theorem summable {ι} {f : ι → Curve} (h : ∀ ρ > 0, Tendsto (fun i => gauss ρ (f i)) cofinite (𝓝 0)) : Summable f := by
  refine summable_iff_vanishing.2 fun U m => ?_
  have : Tendsto (fun I : Finset ι => ∑ i ∈ I, f i) (cofinite.smallSets.comap ((↑) : Finset ι → Set ι)) (𝓝 0) := tendsto_zero.2 fun ρ p =>
    tendsto_order.2 ⟨by simp, fun ε e => ((eventually_smallSets_forall.2 ((h ρ p).eventually_lt_const e)).comap _).mono fun I => Valuation.map_sum_lt _ e.ne'⟩
  obtain ⟨s, n, k⟩ := (hasBasis_cofinite.smallSets.comap _).mem_iff.1 (this m)
  exact ⟨n.toFinset, fun I d => k fun i a b => Finset.disjoint_left.1 d a (by simpa)⟩
theorem dvd_of_tendsto {h : ℕ → Curve} (t : Tendsto (fun n => g * h n) atTop (𝓝 f)) : g ∣ f := by
  rcases eq_or_ne g 0 with rfl | o
  · simpa [eq_comm] using t
  obtain ⟨q, s⟩ : Summable fun n => h (n + 1) - h n := summable fun ρ p => by
    have := ((tendsto_add_atTop_iff_nat 1).2 t).sub t
    rw [sub_self] at this
    simpa [Nat.cofinite_eq_atTop, ← mul_sub, gauss_eq_zero p, o] using (tendsto_zero.1 this ρ p).const_mul (gauss ρ g)⁻¹
  exact ⟨q + h 0, tendsto_nhds_unique t (by simpa only [Finset.sum_range_sub, sub_add_cancel] using (s.tendsto_sum_nat.add_const (h 0)).const_mul g)⟩

theorem carry_one (p : 0 < ρ) (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ 1) : gauss ρ (teich (a + b) - (teich a + teich b)) ≤ pw ρ :=
  (teich_add p a b).trans (mul_le_of_le_one_right' (max_le h k))
theorem carry_pow (p : 0 < ρ) (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ 1) :
    gauss ρ (teich (a ^ ℓ + b ^ ℓ) - (teich (a ^ ℓ) + teich (b ^ ℓ))) ≤ pw ρ * max ‖b‖₊ (gauss ρ (teich (a + b) - (teich a + teich b))) := by
  simp only [← add_pow_char, map_pow]
  refine val_trans _ ((teich a + teich b) ^ ℓ) ?_ ((val_binomial (M := 1) _ (by simpa) (by simpa)).trans (by simp [gauss_ell p]))
  refine (val_pow_sub (M := 1) _ (by rw [gauss_teich]; exact NormedField.valuation.map_add_le h k) (Valuation.map_add_le _ (by simpa) (by simpa))).trans
    (max_le (by simp [gauss_ell p]) ?_)
  have := carry_one p h k
  exact (pow_le_pow_of_le_one (by simp) (this.trans (negPower_le_one.2 p.le)) prime.two_le).trans (by rw [sq]; exact mul_le_mul' this (le_max_right ..))
theorem pow_le_negPower_iff : C ^ ℓ ≤ pw (ℓ * u) ↔ C ≤ pw u := by rw [mul_comm, ← negPower_pow, pow_le_pow_iff_left₀ (by simp) (by simp) prime.ne_zero]
theorem exists_ell_mul (v : ℝ) : ∃ u, v = ℓ * u := ⟨v / ℓ, (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 prime.ne_zero)).symm⟩
theorem carry_le (p : 0 < ρ) (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ pw (ℓ * u)) (o : 0 ≤ u) (l : (ℓ - 1) * u ≤ ρ) :
    gauss ρ (teich (a + b) - teich a - teich b) ≤ pw (ρ + u) := le_of_pow (powNeg_lt_one_iff.2 p) fun n => by
  have := two_le
  rw [sub_sub]
  induction n generalizing a b u with
  | zero => exact (carry_one p h (k.trans (negPower_le_one.2 (by positivity)))).trans (by simp [p.le])
  | succ n i =>
    obtain ⟨a, rfl⟩ := a.exists_root
    obtain ⟨b, rfl⟩ := b.exists_root
    obtain ⟨u, rfl⟩ := exists_ell_mul u
    rw [nnnorm_pow, pow_le_negPower_iff] at k
    rw [nnnorm_pow, pow_le_one_iff prime.ne_zero] at h
    have q : 0 ≤ u := by nlinarith
    have l : (ℓ - 1) * u ≤ ρ := by nlinarith [mul_nonneg q (sq_nonneg (ℓ - 1 : ℝ))]
    grw [carry_pow p h (k.trans (by simpa)), i h k q l, k, ← max_assoc, max_eq_left (a := pw _) (negPower_anti (by linarith)), mul_max, pw_add, pow_succ']
theorem teich_sub_le (p : 0 < ρ) (h : ‖a‖₊ ≤ 1) (k : ‖b‖₊ ≤ pw (ℓ * u)) (o : 0 ≤ u) (l : (ℓ - 1) * u ≤ ρ) : gauss ρ (teich (a + b) - teich a) ≤ pw (ℓ * u) :=
  val_le _ _ ((carry_le p h k o l).trans (negPower_anti (by linarith))) (by simpa)

end Curve
end SteinbergForms.Leaf
