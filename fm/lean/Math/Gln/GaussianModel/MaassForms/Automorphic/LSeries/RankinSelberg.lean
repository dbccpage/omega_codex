import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Eigenvalues
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Horocycle
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.AbelSummation
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.PrimeSums

noncomputable section
namespace Maass.Automorphic.Series
open Statement Filter Topology Set Real
open scoped UpperHalfPlane
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ}

def sifted (B : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℝ := if ∃ p < B, p.Prime ∧ p ∣ n then 0 else ‖a n‖ ^ 2

theorem sifted_nonneg (B : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ sifted B a n := by unfold sifted; positivity

theorem norm_div_sqrt (c : ℂ) (n : ℕ) : ‖c / √n‖ ^ 2 = ‖c‖ ^ 2 / n := by simp [div_pow]

theorem norm_ex_sub_le (x y : ℝ) : ‖ex x - ex y‖ ≤ 2 * π * |x - y| := by
  obtain ⟨x, rfl⟩ := add_right_surjective y x
  rw [ex_add, ← sub_one_mul, norm_mul, norm_ex, ex, mul_comm _ Complex.I, mul_assoc Complex.I]
  simpa [abs_of_pos pi_pos] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * x)

variable (h : IsEigenform N f a) (z : N ≠ 0)
include h z

theorem rankin_le : ∃ K, ∀ s ∈ Ioc (1 : ℝ) 2, ∀ t : Finset ℕ, ∑ n ∈ t, ‖a n‖ ^ 2 * n ^ (-s) ≤ K / (s - 1) := by
  obtain ⟨ε, Y, p, w⟩ := h.exists_unit z
  obtain ⟨C, b⟩ := h.bounded z
  have c := h.isPeriodic.continuous
  refine series_le (ψ := fun y => ‖coeff f ε y‖ ^ 2) (C := ∫ _ in (0 : ℝ)..1, C ^ 2) (fun _ => by positivity) (fun _ => by positivity) p
    (((continuousOn_coeff c ε).continuousAt (Ioi_mem_nhds p)).norm.pow 2) (by positivity) fun y p t => ?_
  have e := sum_le_hasSum (t.image fun n : ℕ => (ε * n : ℤ)) (fun _ _ => by positivity) (parseval c y)
  rw [Finset.sum_image fun _ => by simp] at e
  simp only [h.coeff_unit z ε _ p, norm_mul, mul_pow, norm_div_sqrt] at e
  exact e.trans (intervalIntegral.integral_mono zero_le_one (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const
    fun x => pow_le_pow_left₀ (norm_nonneg _) (b _) 2)

theorem lSeriesSummable (s : ℂ) (l : 1 < s.re) : LSeriesSummable a s := by
  obtain ⟨K, k⟩ := rankin_le h z
  obtain ⟨σ, i, j⟩ : ∃ σ ∈ Ioc 1 2, σ ≤ s.re := ⟨_, ⟨lt_min l one_lt_two, min_le_right ..⟩, min_le_left ..⟩
  refine .of_re_le_re (s := σ) j (((summable_of_sum_le (fun _ => by dsimp; positivity) (k σ i)).add (summable_nat_rpow.2 (neg_lt_neg i.1))).of_norm_bounded fun n => ?_)
  rw [LSeries.norm_term_eq]; split_ifs
  · positivity
  rw [← add_one_mul, rpow_neg n.cast_nonneg, Complex.ofReal_re, div_eq_mul_inv]
  gcongr; nlinarith [sq_nonneg (‖a n‖ - 1)]

theorem le_rankin (B : ℕ) : ∃ K > 0, ∀ s ∈ Ioc (1 : ℝ) 2, Summable (fun n => sifted B a n * n ^ (-s)) → K / (s - 1) ≤ ∑' n, sifted B a n * n ^ (-s) := by
  obtain ⟨M, m, g, C, I, k⟩ := (Invariant.of_gamma0 h.isPeriodic.continuous h.invariant).exists_sieved_coeff z (.range B)
  choose θ u v k using k
  have G := I.continuous
  obtain ⟨ε, Y, p, w⟩ := h.exists_unit z
  obtain ⟨x, w⟩ : ∃ x, g (pt (2⁻¹ + x) Y) ≠ g (pt x Y) := by
    by_contra! n
    have e := co_shift (I.isPeriodic.periodic Y) 2⁻¹ ε
    rw [funext n, ← coeff, k, eq_comm, mul_eq_right₀ (mul_ne_zero (by simp [v, Int.natCast_dvd, Nat.not_prime_one]) w)] at e
    simpa using Int.natCast_dvd.1 ((ex_div_eq_one (n := ε) two_ne_zero).1 e)
  obtain ⟨t, c, o, l⟩ := I.oscillates_on_low_horocycle m p w
  obtain ⟨D, -, d⟩ := h.coeff_le z 0
  obtain ⟨E, -, e⟩ := h.coeff_le z 2
  have W n y (p : 0 < y) : ‖coeff f n y‖ ≤ (D + E) / (1 + y ^ 2) := by
    have d := d n y p; have e := e n y p
    field_simp at d e ⊢; linarith
  obtain ⟨K, r⟩ := exists_gt ((2 * π * |2 * t| * C * (D + E)) ^ 2)
  have K0 := (sq_nonneg _).trans_lt r
  refine le_series (sifted_nonneg B a) (c := c / (K + K)) (by positivity) ?_
  filter_upwards [l, self_mem_nhdsWithin] with y l (p : 0 < y)
  let T (n : ℕ) := sifted B a n / n * (n * y / (1 + (n * y) ^ 2)) ^ 2
  have S : Summable T := by
    obtain ⟨A, b⟩ := h.norm_le z
    refine ((summable_nat_pow_inv.2 one_lt_two).mul_left (A ^ 2 / y ^ 2)).of_nonneg_of_le (fun n => by have := sifted_nonneg B a n; positivity) fun n => ?_
    obtain rfl | o := n.eq_zero_or_pos
    · simp [T]
    simp only [T, sifted]; split_ifs
    · rw [zero_div, zero_mul]; positivity
    grw [← norm_div_sqrt, b n, ← le_add_of_nonneg_left zero_le_one]; exact le_of_eq (by field_simp)
  have b (ε : ℤˣ) (n : ℕ) (j : ℤ) (e : j = ε * n) : ‖(ex (j * (t * y)) - ex (j * (-t * y))) * coeff g j y‖ ^ 2 ≤ K * T n := by
    obtain rfl | o := n.eq_zero_or_pos
    · simp [T, k, e, h.coeff_zero z]
    simp only [T, sifted, k]; split_ifs with i
    · simp [(v j).2 (by simpa [e, Int.natCast_dvd_natCast] using i)]
    have q : |j * (t * y) - j * (-t * y)| = |2 * t| * (n * y) := by
      rw [show j * (t * y) - j * (-t * y) = 2 * t * (j * y) by ring]
      obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [e, abs_of_pos p]
    have := (norm_nonneg _).trans (u j)
    grw [norm_mul, norm_mul, norm_ex_sub_le, q, u j, e, h.coeff_unit z ε n p, norm_mul, W _ _ (by positivity), ← r, ← norm_div_sqrt]
    exact le_of_eq (by ring)
  have P := parseval (f := (fun z => g ((t * y) +ᵥ z)) - fun z => g ((-t * y) +ᵥ z)) (by fun_prop) y
  simp (disch := fun_prop) only [coeff_sub, I.isPeriodic.coeff_shift, ← sub_mul, Pi.sub_apply, vadd_pt] at P
  rw [div_le_iff₀' (by positivity), add_mul]
  exact (le_add_of_le_of_nonneg l (sq_nonneg _)).trans (hasSum_le (fun n : ℕ => add_le_add (b 1 n n (by simp)) (b (-1) n (-n) (by simp)))
    P.nat_add_neg ((S.hasSum.mul_left K).add (S.hasSum.mul_left K)))

theorem norm_prime_pow_le {p : ℕ} (P : p.Prime) {A : ℝ} (b : ‖a p‖ ≤ A) (k : ℕ) : ‖a (p ^ k)‖ ≤ (A + 1) ^ k := by
  have o := (norm_nonneg _).trans b
  induction k using Nat.twoStepInduction with
  | zero => simp [h.map_one z]
  | one => simp only [pow_one]; linarith
  | more k u v =>
    rw [h.prime_mul z P]
    refine (norm_sub_le_of_le (norm_mul_le_of_le b v) (norm_mul_le_of_le (r₁ := 1) (by split_ifs <;> simp) u)).trans ?_
    linear_combination (A + 1) ^ k * o

theorem mean_square {b : ℕ → ℝ} (e : ∀ p, p.Prime → ¬p ∣ N → a p = b p) {A : ℝ} (l : ∀ p, p.Prime → |b p| ≤ A) :
    ∃ C, ∀ s ∈ Ioc (1 : ℝ) 2, |∑' p : Nat.Primes, b p ^ 2 * (p : ℝ) ^ (-s) + log (s - 1)| ≤ C := by
  obtain ⟨B, k⟩ := ((eventually_gt_atTop N).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (A + 1) ^ 2))).exists_forall_of_atTop
  replace e p (P : p.Prime) (i : B ≤ p) := e p P (Nat.not_dvd_of_pos_of_lt z.bot_lt (k p i).1)
  have o : sifted B a 1 = 1 := by simp [sifted, h.map_one z, Nat.not_prime_one]
  obtain ⟨C, c⟩ := log_series (sifted_nonneg B a) o (K := (A + 1) ^ 2) (fun {m n} c => by
      have e : (∃ p < B, p.Prime ∧ p ∣ m * n) ↔ (∃ p < B, p.Prime ∧ p ∣ m) ∨ ∃ p < B, p.Prime ∧ p ∣ n := by grind [Nat.Prime.dvd_mul]
      simp only [sifted, e, ite_or, h.map_mul z c]; split_ifs <;> simp [mul_pow]) fun p P => by
    obtain i | i := lt_or_ge p B
    · refine ⟨0, by simp [sq_nonneg], by simp, ?_⟩
      rintro (_ | j)
      exacts [by simp [o], by rw [sifted, ite_eq_left ⟨p, i, P, by simp⟩]; simp]
    refine ⟨_, ⟨sq_nonneg _, le_rfl⟩, (k p i).2, fun j => ?_⟩
    unfold sifted; split_ifs
    · positivity
    grw [norm_prime_pow_le h z P (A := A) (by simpa [e p P i] using l p P), pow_right_comm]
  obtain ⟨U, u⟩ := rankin_le h z
  obtain ⟨V, V0, v⟩ := le_rankin h z B
  have F : Summable fun p : Nat.Primes => if p < B then b p ^ 2 else 0 :=
    (summable_of_ne_finset_zero (s := .range B) (f := fun p => if p < B then b p ^ 2 else 0) (by grind)).comp_injective Nat.Primes.coe_nat_injective
  refine ⟨max |log V| |log U| + C + ∑' p : Nat.Primes, if p < B then b p ^ 2 else 0, fun s i => ?_⟩
  have n n : 0 ≤ sifted B a n * n ^ (-s) := mul_nonneg (sifted_nonneg ..) (by positivity)
  replace u t : ∑ n ∈ t, sifted B a n * n ^ (-s) ≤ U / (s - 1) := by grw [← u s i t]; gcongr; unfold sifted; split_ifs <;> simp
  have S := summable_of_sum_le n u
  replace u := S.tsum_le_of_sum_le u
  replace v := v s i S
  have p := sub_pos.2 i.1
  have q := (div_pos V0 p).trans_le v
  have L := abs_le_max_abs_abs (log_le_log V0 ((div_le_iff₀ p).1 v)) (log_le_log (by positivity) ((le_div_iff₀ p).1 u))
  rw [log_mul q.ne' p.ne'] at L
  have d (p : Nat.Primes) : ‖b p ^ 2 * (p : ℝ) ^ (-s) - sifted B a p * (p : ℝ) ^ (-s)‖ ≤ if p < B then b p ^ 2 else 0 := by
    split_ifs with j
    · rw [sifted, ite_eq_left ⟨p, j, p.2, dvd_rfl⟩, zero_mul, sub_zero, norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) (rpow_le_one_of_one_le_of_nonpos (mod_cast p.2.pos) (by linarith))
    · rw [sifted, ite_eq_right fun ⟨r, i, P, d⟩ => j ((Nat.prime_dvd_prime_iff_eq P p.2).1 d ▸ i), e p p.2 (not_lt.1 j)]; simp
  have E := (F.of_norm_bounded d).tsum_add (summable_primes S)
  simp only [sub_add_cancel] at E
  replace d := abs_le.1 (tsum_of_norm_bounded F.hasSum d)
  replace c := c s i.1 S
  rw [abs_le] at L c ⊢
  constructor <;> linarith

end Maass.Automorphic.Series
