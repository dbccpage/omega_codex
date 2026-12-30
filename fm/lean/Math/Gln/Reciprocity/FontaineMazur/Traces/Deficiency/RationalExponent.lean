import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ExponentiallySmall
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.AuxiliaryPolynomial

noncomputable section

open Finset Real Filter Topology

namespace FontaineMazurTheory.Traces.Deficiency.Spectrum

variable {S : Spectrum} {J : Type} [Fintype J]

theorem sum_eq_zero {q : ℕ} (good : S.Good q) (c : J → ℤ) (k : J → ℕ) {H : ℝ} (one : 1 ≤ H)
    (bound : ∑ a, |(c a : ℝ)| * ((q : ℝ) ^ S.θ) ^ k a ≤ H)
    (small : |∑ a, c a * S.b q ^ k a| * H ^ Fintype.card S.I < 1) : ∑ a, c a * S.b q ^ k a = 0 := by
  obtain ⟨i, hi⟩ := S.exists_eq q
  have rational (P : Polynomial ℚ) : ∑ i, P.aeval (S.β q i) ∈ (⊥ : Subalgebra ℚ ℂ) := by
    simp only [Polynomial.aeval_eq_sum_range]
    rw [sum_comm]
    exact sum_mem fun j _ => by rw [← smul_sum]; exact Subalgebra.smul_mem _ (S.rational q j) _
  by_contra ne
  have := one_le_norm_mul_pow (z := fun i => ∑ a, c a * S.β q i ^ k a) (i := i)
    (fun i => .sum _ fun a _ => (isIntegral_algebraMap (x := c a)).mul ((S.isIntegral q i).pow _))
    (fun j => by simpa using rational ((∑ a, (c a : Polynomial ℚ) * .X ^ k a) ^ j)) one
    (fun i => le_trans (norm_sum_le_of_le _ fun a _ => by
      grw [norm_mul, norm_pow, Complex.norm_intCast, (S.norm_le q i).trans (S.le_rpow good)]) bound)
    (by simp only [hi]; exact_mod_cast ne)
  simp only [hi] at this
  rw [← norm_eq_abs] at small
  exact small.not_ge (mod_cast this)

theorem abs_sum_sub_le {q K : ℕ} (good : S.Good q) (c : J → ℤ) (k : J → ℕ) (hk : ∀ a, k a ≤ K) {H ε : ℝ}
    (bound : ∑ a, |(c a : ℝ)| * ((q : ℝ) ^ S.θ) ^ k a ≤ H) (near : (1 - ε) * (q : ℝ) ^ S.θ ≤ S.b q) :
    |∑ a, c a * S.b q ^ k a - ∑ a, c a * ((q : ℝ) ^ S.θ) ^ k a| ≤ H * (K * ε) := by
  have pos := rpow_pos_of_pos (S.pos good) S.θ
  have le := S.le_rpow good
  have nonneg := S.b_nonneg q
  generalize (q : ℝ) ^ S.θ = x at *
  have εpos : 0 ≤ ε := by nlinarith
  grw [← bound, sum_mul, ← sum_sub_distrib, abs_sum_le_sum_abs]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub, abs_mul, mul_assoc]
  gcongr
  have := one_add_mul_sub_le_pow (a := S.b q / x) (by linarith [div_nonneg nonneg pos.le]) (k a)
  rw [div_pow, le_div_iff₀ (by positivity)] at this
  grw [← (le_div_iff₀ pos).2 near] at this
  grw [abs_of_nonpos (sub_nonpos.2 (by gcongr)), ← hk a]
  linarith

theorem FewPrimesBelow.frequently_cluster {f : ℝ → ℝ → ℝ} (h : S.FewPrimesBelow f) {A : ℕ} (hA : 3 ≤ A) (m : ℕ) :
    ∃ᶠ n : ℝ in atTop, ∃ s : Finset ℕ, m < #s ∧ ∀ q ∈ s, S.Good q ∧
      (q : ℝ) ∈ Set.Icc (n ^ 2) ((n + 1) ^ 2) ∧ q ≤ n ^ 3 ∧ f (log (n ^ A)) q ≤ S.b q := by
  obtain ⟨C, few⟩ := h
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have half := (tendsto_log_atTop.comp cast).atTop_mul_const (one_half_pos)
  refine cast.frequently (frequently_many_primes.mp ?_)
  filter_upwards [(tendsto_log_atTop.comp ((tendsto_pow_atTop (n := A) (by omega)).comp cast)).eventually few,
    cast.eventually_ge_atTop 3, eventually_forall_ge_atTop.2 S.eventually_good,
    half.eventually (eventually_mul_pow_lt_exp (2 * (2 * A) ^ C) C),
    half.eventually (eventually_mul_pow_lt_exp (2 * m) 0)] with n few three good h₁ h₂ many
  simp only [Function.comp, pow_zero] at few h₁ h₂
  rw [rpow_def_of_pos (by positivity)] at many
  rw [mul_assoc, ← mul_pow, show 2 * A * (log n * (1 / 2)) = log (n ^ A) by rw [log_pow]; ring] at h₁
  refine ⟨{p ∈ Ico (n ^ 2) ((n + 1) ^ 2) | p.Prime} \ S.below (log (n ^ A)) (f (log (n ^ A))),
    lt_of_lt_of_le ?_ (le_card_sdiff _ _), fun q hq => ?_⟩
  · rw [lt_tsub_iff_right, ← Nat.cast_lt (α := ℝ), Nat.cast_add]
    linarith
  · rw [Finset.mem_sdiff, mem_filter, mem_Ico] at hq
    obtain ⟨⟨⟨ge, lt⟩, prime⟩, outside⟩ := hq
    have good := good q ((Nat.le_self_pow two_ne_zero n).trans ge) prime
    have le : q ≤ ((n : ℝ) + 1) ^ 2 := mod_cast lt.le
    have cube : q ≤ (n : ℝ) ^ 3 := by nlinarith [show 3 * n ≤ (n : ℝ) ^ 2 by nlinarith]
    refine ⟨good, ⟨mod_cast ge, le⟩, cube, le_of_notMem outside good ?_⟩
    rw [exp_log (by positivity)]
    exact cube.trans (pow_le_pow_right₀ (by linarith) hA)

theorem Nearly.not_irrational (h : S.Nearly) : ¬Irrational S.θ := by
  intro irrational
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + S.θ)
  obtain ⟨K, T, ParameterPos, room, gain⟩ : ∃ K T, 0 < T ∧ (T + 2 * (t * K) + 1) * T + K * T ≤ K * (K * K) ∧
      (K + 3 * (t * K) + 1) * (Fintype.card S.I + 1) + 1 ≤ T := by
    obtain ⟨C, hC⟩ : ∃ C, C = (3 * t + 2) * (Fintype.card S.I + 1) + 1 := ⟨_, rfl⟩
    have Cpos : 0 < C := by omega
    obtain ⟨K, hK⟩ : ∃ K, K = C * (C + 2 * t + 2) := ⟨_, rfl⟩
    have Kpos : 1 ≤ K := hK ▸ Nat.mul_pos Cpos (by omega)
    refine ⟨K, C * K, by positivity, ?_, ?_⟩
    · calc _ ≤ (C * K + 2 * (t * K) + K) * (C * K) + K * (C * K) := by gcongr
        _ = _ := by rw [hK]; ring
    · calc _ ≤ (K + 3 * (t * K) + K) * (Fintype.card S.I + 1) + K := by gcongr
        _ = _ := by rw [hC]; ring
  let e (a : Fin K × Fin K) : ℝ := (a.1 : ℕ) + S.θ * (a.2 : ℕ)
  have θpos := S.θ_nonneg
  have he (a) : e a ≤ (t * K : ℕ) := by
    grw [Nat.cast_mul, ← ht, one_add_mul]
    unfold e
    gcongr <;> omega
  have injective : e.Injective := fun a a' eq => by
    have second : a.2 = a'.2 := by
      by_contra ne
      refine (irrational.mul_intCast (m := (a.2 : ℕ) - (a'.2 : ℕ)) (by omega)).ne_int
        ((a'.1 : ℕ) - (a.1 : ℕ)) ?_
      push_cast
      linear_combination (eq : (_ : ℝ) + _ = _ + _)
    exact Prod.ext (by simpa [e, second, Fin.ext_iff] using eq) second
  generalize t * K = L at *
  obtain ⟨C, coeff_le⟩ := exists_forall_coeff_le injective
  refine h.few_primes_deficiency_exp.frequently_cluster (A := T + 3 * C + 3) (by omega) C ?_
  filter_upwards [eventually_exists_small e (B := K) he ParameterPos (by simpa using room),
    eventually_ge_atTop 3, eventually_ge_atTop ((K : ℝ) * K), eventually_ge_atTop (K : ℝ)]
    with n ⟨c, ne, short, small⟩ three square large ⟨s, many, cluster⟩
  have one : 1 ≤ n := by linarith
  have cube : n ≤ n ^ 3 := le_self_pow₀ one (by simp)
  obtain ⟨H, hH⟩ : ∃ H, H = n ^ (K + 3 * L + 1) := ⟨_, rfl⟩
  have Hone : 1 ≤ H := hH ▸ one_le_pow₀ one
  have tiny : H / n ^ T * H ^ Fintype.card S.I ≤ 1 / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) three_pos, ← pow_succ', one_mul, hH, ← pow_mul]
    grw [three, ← pow_succ]
    exact pow_le_pow_right₀ one gain
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ne
  suffices |(c a : ℝ)| ≤ (n ^ 3) ^ C * (H / n ^ T / (n ^ 3) ^ C) by
    rw [mul_div_cancel₀ _ (by positivity)] at this
    have int : 1 ≤ |(c a : ℝ)| := mod_cast Int.one_le_abs ha
    nlinarith [one_le_pow₀ (n := Fintype.card S.I) Hone]
  refine coeff_le a (fun a => c a) s (by linarith) many fun q hq => ?_
  obtain ⟨good, mem, le, near⟩ := cluster q hq
  refine ⟨⟨(S.one_lt good).le, le⟩, ?_⟩
  have monomial (a : Fin K × Fin K) : (q : ℝ) ^ (a.1 : ℕ) * ((q : ℝ) ^ S.θ) ^ (a.2 : ℕ) = (q : ℝ) ^ e a := by
    rw [rpow_add (S.pos good), rpow_natCast, rpow_mul_natCast q.cast_nonneg]
  let c' (a : Fin K × Fin K) : ℤ := c a * q ^ (a.1 : ℕ)
  have bound : ∑ a, |(c' a : ℝ)| * ((q : ℝ) ^ S.θ) ^ (a.2 : ℕ) ≤ H := by
    refine (sum_le_card_nsmul _ _ (n ^ K * (n ^ 3) ^ L) fun a _ => ?_).trans ?_
    · simp only [c', Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
      grw [mul_assoc, monomial, short, rpow_le_rpow_of_exponent_le (S.one_lt good).le (he a),
        rpow_natCast, le]
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      grw [square, hH]
      exact le_of_eq (by ring)
  have close : |∑ a, c' a * S.b q ^ (a.2 : ℕ) - ∑ a, c a * (q : ℝ) ^ e a| ≤ H / n ^ T / (n ^ 3) ^ C := by
    refine le_trans (le_of_eq ?_)
      ((abs_sum_sub_le good c' (fun a => a.2) (fun a => a.2.2.le) bound near).trans ?_)
    · simp [c', mul_assoc, monomial]
    · grw [exp_neg, exp_log (by positivity), large.trans cube]
      apply le_of_eq; field_simp; ring
  have value : |∑ a, c a * (q : ℝ) ^ e a| ≤ H / n ^ T := (small q mem).trans (by rw [hH]; gcongr; omega)
  rwa [sum_eq_zero good c' (fun a => a.2) Hone bound, zero_sub, abs_neg] at close
  have := ((abs_sub_abs_le_abs_sub _ _).trans close).trans
    (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ one)))
  nlinarith [one_le_pow₀ (n := Fintype.card S.I) Hone]

theorem Nearly.exists_mul_eq (h : S.Nearly) : ∃ a k : ℕ, k ≠ 0 ∧ S.θ * k = a := by
  obtain ⟨x, hx⟩ := not_not.1 h.not_irrational
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (hx ▸ S.θ_nonneg)))
  refine ⟨a, x.den, x.den_ne_zero, ?_⟩
  rw [← hx]
  exact_mod_cast ha ▸ x.mul_den_eq_num

theorem Nearly.fewPrimesBelow_rpow (h : S.Nearly) : S.FewPrimesBelow fun _ p => p ^ S.θ := by
  obtain ⟨a, k, ne, eq⟩ := h.exists_mul_eq
  obtain ⟨C, few⟩ := h.few_primes_deficiency_exp
  obtain ⟨A, hA⟩ : ∃ A, A = a * (Fintype.card S.I + 1) + 1 := ⟨_, rfl⟩
  have Aone : (1 : ℝ) ≤ A := by norm_cast; omega
  refine ⟨2 * C, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (one_pos.trans_le Aone)).eventually few,
    eventually_ge_atTop (A : ℝ), tendsto_exp_atTop.eventually_gt_atTop (k * 2 ^ (Fintype.card S.I + 1))]
    with y few large large'
  simp only [id] at few
  have ypos : 0 < y := by linarith
  refine le_trans (Nat.cast_le.2 (card_le_card fun q hq => by_contra fun outside => ?_))
    (few.trans (by rw [pow_mul, sq]; gcongr))
  obtain ⟨le, good, low⟩ := mem_below.1 hq
  have near := le_of_notMem outside good (le.trans (by gcongr; nlinarith))
  have power : ((q : ℝ) ^ S.θ) ^ k = q ^ a := by rw [← rpow_mul_natCast q.cast_nonneg, eq, rpow_natCast]
  have bound : ∑ i, |((![1, -(q : ℤ) ^ a] i : ℤ) : ℝ)| * ((q : ℝ) ^ S.θ) ^ ![k, 0] i ≤ 2 * exp y ^ a := by
    grw [← le]; simp [power, two_mul]
  have close := abs_sum_sub_le (K := k) good ![1, -(q : ℤ) ^ a] ![k, 0] (by simp) bound near
  rw [show ∑ i, (![1, -(q : ℤ) ^ a] i : ℤ) * ((q : ℝ) ^ S.θ) ^ ![k, 0] i = 0 by simp [power], sub_zero] at close
  have zero := sum_eq_zero good ![1, -(q : ℤ) ^ a] ![k, 0]
    (by linarith [one_le_pow₀ (n := a) (one_le_exp ypos.le)]) bound (by
      grw [close]
      refine lt_of_eq_of_lt ?_ ((div_lt_one (exp_pos y)).2 large')
      rw [exp_neg, exp_nat_mul, hA]
      field_simp; ring)
  refine (pow_lt_pow_left₀ low (S.b_nonneg q) ne).ne ?_
  simpa [power, add_neg_eq_zero] using zero

theorem Nearly.θ_eq_zero (h : S.Nearly) (unit : ∀ p, S.Good p → IsIntegral ℤ (S.b p : ℂ)⁻¹) : S.θ = 0 := by
  obtain ⟨a, k, ne, eq⟩ := h.exists_mul_eq
  obtain ⟨_, s, pos, cluster⟩ := (h.fewPrimesBelow_rpow.frequently_cluster le_rfl 0).exists
  obtain ⟨q, hq⟩ := card_pos.1 pos
  obtain ⟨good, -, -, ge⟩ := cluster q hq
  have integral : IsIntegral ℤ (algebraMap ℚ ℂ (q ^ a)⁻¹) := by
    convert (unit q good).pow k
    rw [(S.le_rpow good).antisymm ge, inv_pow, ← Complex.ofReal_pow, ← rpow_mul_natCast q.cast_nonneg, eq]
    simp
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 <|
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 integral
  have qpos := (S.prime good).pos
  have product : (q : ℤ) ^ a * n = 1 := by
    rw [eq_intCast] at hn
    qify
    rw [hn]; field_simp
  have : q ^ a = 1 := mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) product
  obtain rfl : a = 0 := by simpa [(S.prime good).ne_one] using this
  simpa [ne] using eq

end FontaineMazurTheory.Traces.Deficiency.Spectrum
