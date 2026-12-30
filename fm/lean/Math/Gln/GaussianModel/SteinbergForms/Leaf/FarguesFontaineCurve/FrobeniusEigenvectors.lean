import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.Logarithm

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {ρ r u v γ : ℝ} {C : ℝ≥0}
namespace Curve
open Roots (fn frob_fn)
variable {f : Curve} {a b : Tilted}

section
variable (h : f.frob = ℓ * f)
include h
theorem eigen_iff (p : 0 < ρ) : gauss (ℓ * ρ) f ≤ pw (ℓ * u) ↔ gauss ρ f ≤ pw (ρ + u) := by
  rw [← pow_le_negPower_iff (u := ρ + u), ← gauss_frob p, h, map_mul, gauss_ell (by nlinarith [two_le]), mul_add, pw_add]; simp
theorem eigen_move (o : 0 < u) (a : ρ ∈ Set.Icc ((ℓ - 1) * u) (ℓ * ((ℓ - 1) * u))) (b : r ∈ Set.Icc ((ℓ - 1) * u) (ℓ * ((ℓ - 1) * u)))
    (l : gauss ρ f ≤ pw (ℓ * u)) : gauss r f ≤ pw (ℓ * u) := by
  have := two_le
  obtain ⟨ρ, rfl⟩ := exists_ell_mul ρ
  have t : 0 < (ℓ - 1) * u := by nlinarith
  have p : 0 < ρ := by nlinarith [a.1]
  have k : gauss ((ℓ - 1) * u) f ≤ pw (ℓ * u) := by
    grw [schwarz p (le_of_mul_le_mul_left a.2 (by linarith)) a.1 1, l, (eigen_iff h p).1 l, ← pw_add]
    exact max_le (negPower_anti (by push_cast; linarith)) (by simp)
  exact (maximum t b.1 b.2 f).trans (max_le k ((eigen_iff h t).2 (k.trans (negPower_anti (by linarith)))))
omit h in
theorem middle (o : 0 < u) (a : 0 ≤ γ) (b : ℓ * γ ≤ u / 2) : ℓ * u - u / 2 ∈ Set.Icc ((ℓ - 1) * (u + γ)) (ℓ * ((ℓ - 1) * (u + γ))) := by
  have := two_le
  have : u ≤ (ℓ - 1) * (u + γ) := by nlinarith
  constructor <;> nlinarith
theorem eigen_zero (l : ∀ r, ∃ ρ ≥ r, gauss ρ f ≤ 1) : f = 0 := by
  have := two_le
  suffices ∀ n : ℕ, ∀ ρ > 0, gauss ρ f ≤ pw (ρ * n) from eq_zero fun ρ p => le_zero_iff.1 (le_of_pow (powNeg_lt_one_iff.2 p) fun n => by simp [negPower_pow, this n ρ p])
  intro n
  induction n with intro ρ p
  | zero =>
    by_contra! k
    obtain ⟨v, e⟩ := exists_eq_negPower k.pos
    obtain ⟨R, a, b⟩ := l (ℓ * ρ)
    obtain ⟨u, rfl⟩ := exists_ell_mul v
    have := (eigen_iff h p).1 ((maximum p (by nlinarith) a f).trans (max_le e.le (b.trans (by simpa [e] using k.le))))
    simp only [e, negPower_le_negPower, powNeg_lt_powNeg_iff, Nat.cast_zero] at this k; nlinarith
  | succ n i => rw [Nat.cast_succ, mul_add_one, add_comm, ← eigen_iff h p, ← mul_assoc]; exact i _ (by positivity)
theorem eigen_bound : ∃ u > 0, gauss ((ℓ - 1) * u) f ≤ pw (ℓ * u) := by
  have := two_le
  obtain ⟨v, e⟩ := exists_eq_negPower (c := gauss (ℓ - 1) f + 1) (by simp)
  have k (n : ℕ) : ∃ u > 0, gauss ((ℓ - 1) * u) f ≤ pw (u * (v + n)) := by
    induction n with
    | zero => exact ⟨1, by simp [← e]⟩
    | succ n i =>
      obtain ⟨u, o, l⟩ := i
      obtain ⟨u, rfl⟩ := exists_ell_mul u
      have o : 0 < u := by nlinarith
      rw [mul_left_comm, mul_assoc, eigen_iff h (by nlinarith)] at l
      exact ⟨u, o, l.trans (negPower_anti (by push_cast; nlinarith))⟩
  obtain ⟨n, a⟩ := exists_nat_ge (ℓ - v)
  obtain ⟨u, o, l⟩ := k n
  exact ⟨u, o, l.trans (negPower_anti (by nlinarith))⟩

theorem eigen_eq {Φ : Tilted → Curve} (o : 0 < v) (l : gauss ((ℓ - 1) * v) f ≤ pw (ℓ * v)) (z : Φ 0 = 0) (e : ∀ a, ‖a‖₊ < 1 → (Φ a).frob = ℓ * Φ a)
    (near : ∀ u ≥ v, ∀ a b, ‖a‖₊ ≤ pw (ℓ * v) → ‖b‖₊ ≤ pw (ℓ * u) → gauss (ℓ * u - u / 2) (Φ (a + b) - Φ a - teich b) ≤ pw (ℓ * u + v / 2)) :
    ∃ a, ‖a‖₊ ≤ pw (ℓ * v) ∧ f = Φ a := by
  have := two_le
  obtain ⟨γ, g⟩ := exists_ell_mul (v / 2)
  have q : 0 < γ := by nlinarith
  have e {a : Tilted} (b : ‖a‖₊ ≤ pw (ℓ * v)) : (f - Φ a).frob = ℓ * (f - Φ a) := by rw [map_sub, h, e a (b.trans_lt (powNeg_lt_one_iff.2 (by positivity))), mul_sub]
  have mid {u : ℝ} (k : v ≤ u) := add_zero u ▸ middle (o.trans_le k) le_rfl (by linarith)
  have left {u : ℝ} (k : v ≤ u) := Set.left_mem_Icc.2 ((mid k).1.trans (mid k).2)
  let P (u : ℝ) (a : Tilted) := v ≤ u ∧ ‖a‖₊ ≤ pw (ℓ * v) ∧ gauss ((ℓ - 1) * u) (f - Φ a) ≤ pw (ℓ * u)
  have step (u a) : P u a → ∃ b, ‖b‖₊ ≤ pw (ℓ * u) ∧ P (u + γ) (a + b) := by
    rintro ⟨k, m, l⟩
    have p := o.trans_le k
    have : u ≤ (ℓ - 1) * u := by nlinarith
    obtain ⟨b, n, t⟩ := exists_teich (by linarith) (half_pos p).le (negPower_pos _) l (eigen_move (e m) p (left k) ⟨by linarith, by nlinarith⟩ l)
    refine ⟨b, n, by linarith, NormedField.valuation.map_add_le m (n.trans (by gcongr)), ?_⟩
    refine eigen_move (e (NormedField.valuation.map_add_le m (n.trans (by gcongr)))) (by linarith) (middle p q.le (by linarith)) (left (by linarith)) ?_
    rw [show (ℓ - 1) * u + u / 2 = ℓ * u - u / 2 by ring, ← pw_add] at t
    simpa [mul_add, g] using Valuation.map_sub_le _ (t.trans (negPower_anti (by linarith))) (near u k a b m n)
  choose! b s t using step
  let a (n : ℕ) : Tilted := n.rec 0 fun n a => a + b (v + n * γ) a
  have A (n : ℕ) : P (v + n * γ) (a n) := by
    induction n with
    | zero => simpa [P, a, z]
    | succ n i => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact t _ _ i
  have d (n m : ℕ) (k : n ≤ m) : ‖a m - a n‖₊ ≤ pw (ℓ * (v + n * γ)) := by
    induction m, k using Nat.le_induction with
    | base => simp
    | succ m k i => exact add_sub_right_comm (a m) .. ▸ NormedField.valuation.map_add_le i ((s _ _ (A m)).trans (by gcongr))
  obtain ⟨c, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := a) (pw (ℓ * γ)) (pw (ℓ * v)) (powNeg_lt_one_iff.2 (by positivity)) fun n => by
    rw [dist_eq_norm']; exact (d n _ n.le_succ).trans (show _ ≤ pw _ * pw _ ^ n by rw [negPower_pow, ← pw_add]; exact negPower_anti (by linarith))
  have d (n : ℕ) : ‖c - a n‖₊ ≤ pw (ℓ * (v + n * γ)) := le_of_tendsto (t.sub_const _).nnnorm (eventually_atTop.2 ⟨n, d n⟩)
  have m : ‖c‖₊ ≤ pw (ℓ * v) := by simpa [a] using d 0
  refine ⟨c, m, sub_eq_zero.1 (eigen_zero (e m) fun r => ?_)⟩
  obtain ⟨n, i⟩ := exists_lt_nsmul q r
  obtain ⟨k, b, l⟩ := A n
  have x := (eigen_move (e b) (o.trans_le k) (left k) (mid k) l).trans (negPower_le_one.2 (by positivity))
  exact ⟨_, by rw [nsmul_eq_mul] at i; nlinarith, show gauss (ℓ * (v + n * γ) - (v + n * γ) / 2) _ ≤ 1 by
    simpa using Valuation.map_sub_le _ x (val_le _ _ ((near _ k _ _ b (d n)).trans (negPower_le_one.2 (by positivity))) (by
      rw [gauss_teich]; exact (d n).trans (negPower_le_one.2 (by positivity))))⟩

theorem eigen_fn (o : 0 < v) (l : gauss ((ℓ - 1) * v) f ≤ pw (ℓ * v)) : ∃ x : Roots ℂ_[ℓ], ‖x‖₊ ≤ pw (ℓ * v) ∧ f = fn x := by
  have := two_le
  choose! x e using @exists_tilt _
  have e {a : Tilted} (b : ‖a‖₊ ≤ pw (ℓ * v)) := e (b.trans_lt (powNeg_lt_one_iff.2 (by positivity)))
  have n {a : Tilted} (b : ‖a‖₊ ≤ pw (ℓ * v)) : ‖@x a‖₊ = ‖a‖₊ := by rw [← nnnorm_tilt_sub, e b]
  refine (eigen_eq h (Φ := fun a => fn (@x a)) o l (by simp [show @x 0 = 0 by simpa using @n 0]) (by simp) fun u k a b p q => ?_).elim
    fun a h => ⟨_, (n h.1).trans_le h.1, h.2⟩
  have m : ‖a + b‖₊ ≤ _ := NormedField.valuation.map_add_le p (q.trans (by gcongr))
  rw [← map_sub, fn_eq]
  have t := tilt_add (@x (a + b) - @x a) (@x a)
  rw [sub_add_cancel] at t
  generalize @x (a + b) - @x a = y at t
  have d : b = (tilt y - 1) * tilt (@x a) := by linear_combination t + e p - e m
  have s : ‖y‖₊ ≤ pw (ℓ * u) := by rw [d] at q; simpa using q
  refine val_trans _ _ (gauss_log_sub_teichmuller_le s (half_pos o) (by linarith) (by linarith)) ?_
  grw [d, map_mul teich, Valuation.map_sub_swap, ← mul_sub_one, map_mul, ← ex, ex_sub_one (by nlinarith), gauss_teich, nnnorm_tilt_sub, s, n p, p, pw_add]
  exact mul_le_mul' le_rfl (max_le (negPower_anti (by nlinarith)) (negPower_anti (by nlinarith)))
end

theorem fn_le {x : Roots ℂ_[ℓ]} (o : 0 < u) (k : ‖x‖₊ ≤ pw (ℓ * u)) (m : ρ ∈ Set.Icc ((ℓ - 1) * u) (ℓ * ((ℓ - 1) * u))) : gauss ρ (fn x) ≤ pw (ℓ * u) :=
  eigen_move (frob_fn x) o (by simpa using middle o le_rfl (by linarith)) m (fn_eq x ▸ gauss_log_le k o)
theorem left_mem (o : 0 < u) : (ℓ - 1) * u ∈ Set.Icc ((ℓ - 1) * u) (ℓ * ((ℓ - 1) * u)) :=
  ⟨le_rfl, le_mul_of_one_le_left (by nlinarith [two_le]) (by linarith [two_le])⟩

def twist (i : ℤ) : Tilted ≃+* Tilted := frobeniusEquiv Tilted ℓ ^ (-i)
@[simp] theorem twist_zero (a) : twist 0 a = a := rfl
theorem twist_succ (i a) : twist (i + 1) a ^ ℓ = twist i a := by rw [twist, twist, show -i = 1 + -(i + 1) by ring, zpow_one_add]; rfl
theorem twist_neg (n : ℕ) (a) : twist (-n) a = a ^ ℓ ^ n := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, pow_mul, ← i, ← twist_succ]; simp
theorem nnnorm_twist (i a) : ‖twist i a‖₊ = ‖a‖₊ ^ ((ℓ : ℝ) ^ (-i)) := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · obtain ⟨a, rfl⟩ := (twist (-n)).surjective a
    rw [← RingAut.mul_apply, twist_neg, twist, twist, ← zpow_add]
    simpa using (NNReal.pow_rpow_inv_natCast ‖a‖₊ (pow_ne_zero n prime.ne_zero)).symm
  · simp [twist_neg, ← NNReal.rpow_natCast]
def series (a : Tilted) : Curve := ∑' i : ℤ, (ℓ : ℚ_[ℓ]) ^ i • teich (twist i a)
theorem hasSum_series (h : ‖a‖₊ < 1) : HasSum (fun i : ℤ => (ℓ : ℚ_[ℓ]) ^ i • teich (twist i a)) (series a) := by
  refine (Summable.of_nat_of_neg (summable fun ρ p => ?_) (summable fun ρ p => ?_)).hasSum <;> simp only [Nat.cofinite_eq_atTop, (under p).zpow, gauss_teich]
  · exact squeeze (geometric (powNeg_lt_one_iff.2 p) 1) fun n => by grw [nnnorm_twist, NNReal.rpow_le_one h.le (by positivity), negPower_pow, mul_comm ρ, Int.cast_natCast]
  obtain ⟨m, l⟩ := ((tendsto_pow_atTop_atTop_of_one_lt prime.one_lt).eventually (eventually_geometric h 1 (negPower_pos (2 * ρ)))).exists
  refine (tendsto_add_atTop_iff_nat m).1 (squeeze (geometric (powNeg_lt_one_iff.2 p) (pw (-m * ρ))) fun n => ?_)
  rw [mul_one] at l
  grw [twist_neg, nnnorm_pow, pow_add, pow_mul', l, pow_le_pow_of_le_one (by simp) (negPower_le_one.2 (by positivity)) (Nat.lt_pow_self prime.one_lt).le]
  simp only [negPower_pow, ← pw_add]; exact negPower_anti (by push_cast; linarith)
theorem series_pow (h : ‖a‖₊ < 1) : HasSum (fun i : ℤ => (ℓ : ℚ_[ℓ]) ^ i • teich (twist i (a ^ ℓ))) (ℓ * series a) := by
  convert ((Equiv.addRight (-1)).hasSum_iff.2 (hasSum_series h)).mul_left (ℓ : Curve) using 2 with i
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Function.comp, smul_smul, ← zpow_one_add₀ ell_ne, ← twist_succ _ a]; simp
theorem frob_series (a) (h : ‖a‖₊ < 1) : (series a).frob = ℓ * series a :=
  ((hasSum_series h).map frob continuous_frob).unique (by simpa [Function.comp_def] using series_pow h)
theorem hasSum_le {g : ℤ → Curve} (p : 0 < ρ) (s : HasSum g f) (h : ∀ i, gauss ρ (g i) ≤ C) : gauss ρ f ≤ C :=
  (under p).le_of_tendsto s (.of_forall fun _ => Valuation.map_sum_le _ fun i _ => h i)
theorem series_near (o : 0 < v) (u) (k : u ≥ v) (a b : Tilted) (x : ‖a‖₊ ≤ pw (ℓ * v)) (y : ‖b‖₊ ≤ pw (ℓ * u)) :
    gauss (ℓ * u - u / 2) (series (a + b) - series a - teich b) ≤ pw (ℓ * u + v / 2) := by
  have := two_le
  have q := o.trans_le k
  have p : 0 < ℓ * u - u / 2 := by nlinarith
  have one : pw (ℓ * v) < 1 := powNeg_lt_one_iff.2 (by positivity)
  have z : ‖a + b‖₊ ≤ _ := NormedField.valuation.map_add_le x (y.trans (by gcongr))
  have t (i) {a : Tilted} (x : ‖a‖₊ ≤ pw (ℓ * v)) : ‖twist i a‖₊ ≤ 1 := nnnorm_twist .. ▸ NNReal.rpow_le_one (x.trans one.le) (by positivity)
  refine hasSum_le p (((hasSum_series (z.trans_lt one)).sub (hasSum_series (x.trans_lt one))).sub (hasSum_ite_eq 0 (teich b))) fun i => ?_
  split_ifs with e
  · simpa [e] using (carry_le p (x.trans one.le) y q.le (by linarith)).trans (negPower_anti (v := ℓ * u + v / 2) (by linarith))
  rw [sub_zero, ← smul_sub, (under p).zpow]
  obtain l | rfl | l : 2 ≤ i ∨ i = 1 ∨ i ≤ -1 := by omega
  · grw [Valuation.map_sub_le (g := 1) _ (by simpa only [gauss_teich] using t i z) (by simpa using t i x), mul_one]
    rify at l; exact negPower_anti (by nlinarith)
  · obtain ⟨w, rfl⟩ := exists_ell_mul u
    have : 0 < w := by nlinarith
    grw [map_add, teich_sub_le p (t 1 x) (by rwa [← pow_le_negPower_iff, ← nnnorm_pow, show twist 1 b ^ ℓ = b from twist_succ 0 b]) this.le (by nlinarith), ← pw_add]
    exact negPower_anti (by push_cast; linarith)
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (a := i) (by omega)
    have l : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
    have s := teich_sub_le p (x.trans one.le) y q.le (by linarith)
    have m : pw (ℓ * v) ≤ pw (v / 2) := negPower_anti (by nlinarith)
    grw [twist_neg, twist_neg, map_pow, map_pow, pow_pow_sub_le (κ := pw (v / 2)) (by simpa using z.trans m) (by simpa using x.trans m) (negPower_le_one.2 (by positivity))
      (s.trans (by rw [gauss_ell p, ← pw_add]; exact negPower_anti (by linarith))), s, gauss_ell p]
    simp only [negPower_pow, ← pw_add]; exact negPower_anti (by push_cast; nlinarith)
theorem series_inj (h : ‖a‖₊ < 1) (k : ‖b‖₊ < 1) (e : series a = series b) : a = b := by
  by_contra n
  obtain ⟨u, p, x⟩ := exists_depth (κ := ‖a - b‖₊) (by simpa [sub_eq_zero]) (NormedField.valuation.map_sub_lt h k)
  obtain ⟨v, q, y⟩ := exists_depth_le k
  have o := lt_min p q
  have := series_near o u (min_le_left ..) b _ (y.trans (by gcongr; simp)) x.le
  rw [add_sub_cancel, e, sub_self, zero_sub, Valuation.map_neg, gauss_teich, x, negPower_le_negPower] at this; linarith
theorem exists_series (x : Roots ℂ_[ℓ]) : ∃ a, ‖a‖₊ ≤ ‖x‖₊ ∧ fn x = series a := by
  rcases eq_or_ne x 0 with rfl | o
  · simp [series]
  obtain ⟨u, p, e, -⟩ := exists_size o
  exact e ▸ eigen_eq (frob_fn x) p (fn_le p e.le (left_mem p)) (by simp [series]) frob_series (series_near p)
theorem fn_middle {x : Roots ℂ_[ℓ]} (o : 0 < u) (k : ‖x‖₊ = pw (ℓ * u)) : gauss (ℓ * u - u / 2) (fn x) = ‖x‖₊ := by
  rw [fn_eq, Valuation.map_eq_of_sub_lt _ ((gauss_log_sub_teichmuller_le k.le (half_pos o) (by linarith) (by linarith)).trans_lt (by simpa [k]))]; simp
end Curve

namespace Roots
open SteinbergForms.Leaf.Curve

theorem fn_injective : Function.Injective (fn (K := K)) := (injective_iff_map_eq_zero _).2 fun x h => by
  by_contra o
  obtain ⟨u, p, e, -⟩ := exists_size (mt up_eq_zero.1 o)
  simpa [h, o] using (fn_middle p e).symm
theorem exists_fn {f : Curve} (h : f.frob = ℓ * f) : ∃ x : Roots ℂ_[ℓ], fn x = f :=
  have ⟨_, o, l⟩ := eigen_bound h
  (eigen_fn h o l).imp fun _ h => h.2.symm
theorem _root_.SteinbergForms.Leaf.Curve.fn_le_iff {x : Roots K} (o : 0 < u) (m : ρ ∈ Set.Icc ((ℓ - 1) * u) (ℓ * ((ℓ - 1) * u))) :
    gauss ρ (fn x) ≤ pw (ℓ * u) ↔ ‖x‖₊ ≤ pw (ℓ * u) := by
  rw [← fn_up, ← nnnorm_up]; refine ⟨fun l => ?_, (fn_le o · m)⟩
  obtain ⟨y, k, e⟩ := eigen_fn (frob_fn _) o (eigen_move (frob_fn _) o m (left_mem o) l)
  rwa [fn_injective e]

def coord (x : Roots ℂ_[ℓ]) : Tilted := (exists_series x).choose
private theorem coord_le (x : Roots ℂ_[ℓ]) : ‖x.coord‖₊ ≤ ‖x‖₊ := (exists_series x).choose_spec.1
private theorem coord_lt (x : Roots ℂ_[ℓ]) : ‖x.coord‖₊ < 1 := x.coord_le.trans_lt x.norm_lt_one
theorem fn_eq_series (x : Roots ℂ_[ℓ]) : fn x = series x.coord := (exists_series x).choose_spec.2
attribute [irreducible] coord

@[simp] theorem nnnorm_coord (x : Roots ℂ_[ℓ]) : ‖x.coord‖₊ = ‖x‖₊ := x.coord_le.antisymm <| not_lt.1 fun h => by
  obtain ⟨c, a, b⟩ := exists_between h
  obtain ⟨u, o, rfl⟩ := exists_depth a.pos (b.trans x.norm_lt_one)
  refine b.not_ge ((fn_le_iff (ρ := ℓ * u - u / 2) o (by simpa using middle o le_rfl (by linarith))).1 (val_le _ (teich x.coord) ?_ (by simpa using a.le)))
  simpa [fn_eq_series, series] using (series_near o u le_rfl 0 _ (by simp) a.le).trans (negPower_anti (v := ℓ * u) (by linarith))
theorem coord_smul (x : Roots ℂ_[ℓ]) : ((ℓ : ℚ_[ℓ]) • x).coord = x.coord ^ ℓ :=
  series_inj (coord_lt _) (by rw [nnnorm_pow]; exact pow_lt_one' x.coord_lt prime.ne_zero) <| by
    rw [← fn_eq_series, map_smul, fn_eq_series, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; exact (series_pow x.coord_lt).tsum_eq.symm
theorem exists_coord {a : Tilted} (h : ‖a‖ < 1) : ∃ x : Roots ℂ_[ℓ], x.coord = a :=
  (exists_fn (frob_series a h)).imp fun x e => series_inj x.coord_lt h (x.fn_eq_series ▸ e)
theorem gauss_fn_sub (p : 0 < ρ) (x : Roots ℂ_[ℓ]) (I : Finset ℤ) {C : ℝ≥0} (h : ∀ i ∉ I, pw (i * ρ) * ‖x‖₊ ^ ((ℓ : ℝ) ^ (-i)) ≤ C) :
    gauss ρ (fn x - ∑ i ∈ I, (ℓ : ℚ_[ℓ]) ^ i • teich ((ℓ : ℚ_[ℓ]) ^ (-i) • x).coord) ≤ C := by
  have s (i : ℤ) : ((ℓ : ℚ_[ℓ]) ^ (-(i + 1)) • x).coord = twist (i + 1) x.coord ↔ ((ℓ : ℚ_[ℓ]) ^ (-i) • x).coord = twist i x.coord := by
    rw [← (frobenius_inj Tilted ℓ).eq_iff, frobenius_def, frobenius_def, twist_succ, ← coord_smul, smul_smul, ← zpow_one_add₀ Curve.ell_ne]; simp
  have e (i : ℤ) : ((ℓ : ℚ_[ℓ]) ^ (-i) • x).coord = twist i x.coord := by
    induction i with
    | zero => simp
    | succ n i => exact (s _).2 i
    | pred n i => rwa [← s, sub_add_cancel]
  simp only [e, fn_eq_series]
  refine (under p).le_of_tendsto (Tendsto.sub_const (hasSum_series x.coord_lt) _) ((eventually_ge_atTop I).mono fun J l => ?_)
  rw [← Finset.sum_sdiff_eq_sub l]
  exact Valuation.map_sum_le _ fun i m => by simpa only [(under p).zpow, gauss_teich, nnnorm_twist, nnnorm_coord] using h i (Finset.mem_sdiff.1 m).2

theorem gauss_fn {x : Roots K} (a : x.size ≤ ρ) (b : ρ ≤ ℓ * x.size) : gauss ρ (fn x) = ‖x‖₊ := by
  rcases eq_or_ne x 0 with rfl | o
  · simp
  have p := (size_pos o).trans_le a
  obtain ⟨u, q, e, s⟩ := exists_size (mt up_eq_zero.1 o)
  rw [← size_up, s] at a b
  rw [← fn_up, ← nnnorm_up]; refine ((fn_le q e.le ⟨a, b⟩).trans e.ge).antisymm ?_
  rw [fn_eq_series]
  exact ge_of_tendsto (((continuous_gauss ρ).tendsto _).comp (hasSum_series (coord_lt _))) ((eventually_ge_atTop {0}).mono fun I m => by
    simpa [digits] using (digits_le p (I := I) (a := (twist · (up x).coord))).1 le_rfl 0 (by simpa using m))
theorem _root_.SteinbergForms.Leaf.Curve.exists_dominant {x : Roots K} (o : x ≠ 0) (a : x.size < ρ) (b : ρ < ℓ * x.size) :
    ∃ c, ‖c‖₊ = ‖x‖₊ ∧ gauss ρ (fn x - teich c) < ‖c‖₊ := by
  obtain ⟨γ, p, k⟩ := exists_between (lt_min (sub_pos.2 a) (sub_pos.2 b))
  obtain ⟨k, k'⟩ := lt_min_iff.1 k
  obtain ⟨c, -, t⟩ := exists_teich (f := fn x) (r := ρ - γ) (by linarith [size_pos o]) p.le (nnnorm_pos.2 o)
    (gauss_fn (by linarith) (by linarith)).le (gauss_fn (by linarith) (by linarith)).le
  have t := t.trans_lt (mul_lt_of_lt_one_left (nnnorm_pos.2 o) (powNeg_lt_one_iff.2 p))
  rw [sub_add_cancel] at t
  have g := gauss_fn a.le b.le
  have : ‖c‖₊ = ‖x‖₊ := by simpa [g] using (gauss ρ).map_eq_of_sub_lt (x := fn x) (y := teich c) (by rwa [g, Valuation.map_sub_swap])
  exact ⟨c, this, this ▸ t⟩
theorem _root_.SteinbergForms.Leaf.Curve.exists_scale (p : 0 < ρ) {x : Roots K} (o : x ≠ 0) : ∃ c ≠ (0 : ℚ_[ℓ]), (c • x).size ≤ ρ ∧ ρ < ℓ * (c • x).size := by
  have q := size_pos o
  obtain ⟨n, a, b⟩ := exists_mem_Ico_zpow (div_pos p q) (one_lt_two.trans_le two_le)
  refine ⟨ℓ ^ n, zpow_ne_zero _ Curve.ell_ne, ?_⟩
  rw [size_smul, Padic.norm_p_zpow, zpow_neg, inv_inv, ← mul_assoc, ← zpow_one_add₀ (by linarith [two_le]), add_comm]
  exact ⟨(le_div_iff₀ q).1 a, (div_lt_iff₀ q).1 b⟩
theorem gauss_fn_le_iff (p : 0 < ρ) {x y : Roots K} : gauss ρ (fn x) ≤ gauss ρ (fn y) ↔ ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | o
  · simp [gauss_eq_zero p, map_eq_zero_iff _ fn_injective]
  obtain ⟨c, n, a, b⟩ := exists_scale p o
  obtain ⟨u, q, e, s⟩ := exists_size (mt up_eq_zero.1 (smul_ne_zero n o))
  rw [nnnorm_up] at e
  have := fn_le_iff (x := c • x) (ρ := ρ) q (by rw [← s, size_up]; exact ⟨a, b.le⟩)
  nth_rw 1 [← e, ← gauss_fn a b.le, ← e] at this
  rwa [fn.map_smul, fn.map_smul, (under p).smul, (under p).smul, mul_le_mul_iff_right₀ (NNReal.rpow_pos (nnnorm_pos.2 n)), ← NNReal.coe_le_coe (r₁ := ‖c • x‖₊), coe_nnnorm, coe_nnnorm,
    Roots.norm_smul n, Roots.norm_smul n, Real.rpow_le_rpow_iff (by simp) (by simp) (by positivity)] at this

end Roots
end SteinbergForms.Leaf
