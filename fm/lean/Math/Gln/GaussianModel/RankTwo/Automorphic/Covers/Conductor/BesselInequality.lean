import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative

noncomputable section
namespace Automorphic.Conductor
open Complex Set MeasureTheory ComplexConjugate GaussianFoundations.Zeros.LFun
open scoped Finset
variable {a a' g : ℝ → ℂ} {d M y : ℝ} {N : ℕ}

theorem integral_sq_le (p : 0 < N) (X : ℝ) {ε : ℕ → ℂ} (u : ∀ m, ‖ε m‖ = 1) :
    ∫ ξ in Ioi (0 : ℝ), Real.exp (-4⁻¹ * ξ) * ‖∑ m ∈ .range N, ε m * exp (-((X + m * N : ℝ) * I) * ξ)‖ ^ 2 ≤ 5 * N := by
  let z (m n : ℕ) : ℂ := -4⁻¹ + ((n - m : ℝ) * N : ℝ) * I
  have re (m n) : (z m n).re = -4⁻¹ := by simp [z]
  have neg (m n) : (z m n).re < 0 := by simp [re]
  have e (ξ : ℝ) : (Real.exp (-4⁻¹ * ξ) * ‖∑ m ∈ .range N, ε m * exp (-((X + m * N : ℝ) * I) * ξ)‖ ^ 2 : ℝ) =
      ∑ x ∈ .range N ×ˢ .range N, ε x.1 * conj (ε x.2) * exp (z x.1 x.2 * ξ) := by
    rw [ofReal_mul, ofReal_pow, ← mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
    congr! 1 with x
    rw [map_mul, mul_mul_mul_comm, mul_left_comm, ofReal_exp, ← exp_conj, ← exp_add, ← exp_add]
    congr 2; simp [z]; ring
  grw [Real.le_norm_self (∫ _ in _, _)]
  rw [← norm_real, ← integral_complex_ofReal, funext e, integral_finsetSum _ fun _ _ => (integrableOn_exp_mul_complex_Ioi (neg _ _) 0).const_mul _,
    Finset.sum_product]
  refine (norm_sum_le_of_le _ (n := fun _ => 5) fun m hm => (norm_sum_le_of_le _ (n := fun n => (if m = n then 4 else 0) + (N : ℝ)⁻¹)
    fun n _ => ?_).trans ?_).trans (by simp [mul_comm])
  · rw [integral_const_mul, integral_exp_mul_complex_Ioi (neg _ _)]
    suffices ‖z m n‖⁻¹ ≤ (if m = n then 4 else 0) + (N : ℝ)⁻¹ by simpa [u]
    split_ifs with h
    · simp [z, h]
    have : (1 : ℝ) ≤ |(n - m : ℝ)| := mod_cast Int.one_le_abs (z := n - m) (by omega)
    rw [zero_add]; gcongr; grw [← abs_im_le_norm]; simpa [z, abs_mul, p]
  · norm_num [Finset.sum_add_distrib, Finset.mem_range.1 hm, p.ne']

theorem sum_transform_le (p : 0 < N) (X : ℝ) (M0 : 0 ≤ M) (me : Measurable g) (h : ∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖g ξ‖ ≤ M * Real.exp (-4⁻¹ * ξ)) :
    ∑ m ∈ .range (N ^ 2), ‖∫ ξ in Ioi 0, g ξ * exp (-((X + m * (N ^ 2 : ℕ) : ℝ) * I) * ξ)‖ ≤ 5 * M * N := by
  let E (m : ℕ) (ξ : ℝ) := exp (-((X + m * (N ^ 2 : ℕ) : ℝ) * I) * ξ)
  have one (m ξ) : ‖E m ξ‖ = 1 := by simp [E, norm_exp, sq]
  choose ε u e using fun m => exists_norm_eq_mul_self (∫ ξ in Ioi 0, g ξ * E m ξ)
  let S ξ := ∑ m ∈ .range (N ^ 2), ε m * E m ξ
  have i : IntegrableOn (fun ξ => Real.exp (-4⁻¹ * ξ)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 (by simp)
  have j (m) : IntegrableOn (fun ξ => g ξ * E m ξ) (Ioi 0) := (i.const_mul M).mono' (by fun_prop) (by simpa only [norm_mul, one, mul_one])
  have k : IntegrableOn (fun ξ => Real.exp (-4⁻¹ * ξ) * ‖S ξ‖ ^ 2) (Ioi 0) :=
    i.mul_bdd (c := (N ^ 2) ^ 2) (by fun_prop) (.of_forall fun ξ => by grw [norm_pow, norm_norm, norm_sum_le]; simp [u, one])
  have eq : (∑ m ∈ .range (N ^ 2), ‖∫ ξ in Ioi 0, g ξ * E m ξ‖ : ℝ) = ∫ ξ in Ioi 0, g ξ * S ξ := by
    simp only [S, Finset.mul_sum, mul_left_comm (g _), integral_finsetSum _ fun m _ => (j m).const_mul (ε m), ofReal_sum, e, integral_const_mul]
  grw [Real.le_norm_self (∑ _ ∈ _, _), ← norm_real, eq, norm_integral_le_of_norm_le (((i.const_mul (N ^ 2)).fun_add k).const_mul (M / (2 * N)))]
  · grw [integral_const_mul, integral_add (i.const_mul _) k, integral_const_mul, integral_decay (by simp), integral_sq_le (pow_pos p 2) X u]
    push_cast; field_simp; linarith
  · filter_upwards [h] with ξ h
    grw [norm_mul, h]; field_simp; nlinarith [mul_nonneg M0 (sq_nonneg (N - ‖S ξ‖))]

theorem norm_mul_k2_le {ξ : ℝ} {z s : ℂ} (p : 0 < ξ) (h : ‖z‖ ≤ M * ξ) : ‖z / ξ * k2 s ξ‖ ≤ 4 * M * Real.exp (-(s.re - 4⁻¹) * ξ) := by
  rw [mul_comm 4, mul_assoc]; refine norm_mul_le_of_le (by rwa [norm_div, Complex.norm_of_nonneg p.le, div_le_iff₀ p]) ?_
  grw [norm_k2_le p le_rfl, show 1 + ξ ≤ 4 * Real.exp (ξ / 4) by linarith [Real.add_one_le_exp (ξ / 4)], mul_assoc, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

def drop (a : ℝ → ℂ) (y t : ℝ) : ℂ := arch k1 a (1 / 2 + t * I) - arch k1 a y

theorem sum_drop_le (m : Measurable a) (m' : Measurable a') (b : ∀ ξ, ‖a ξ‖ ≤ d) (b' : ∀ ξ, ‖a' ξ‖ ≤ d) {u u' η : ℝ} (near : |u - u'| ≤ η)
    (h : ∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖a ξ - a' ξ‖ ≤ d * η * ξ) (p : 0 < N) (le : N + 1 ≤ y) (X : ℝ) :
    ∑ m ∈ .range (N ^ 2), dist (drop a y (X + m * (N ^ 2 : ℕ) + u)) (drop a' y (X + m * (N ^ 2 : ℕ) + u')) ≤ 44 * d * η * N := by
  have d0 := (norm_nonneg _).trans (b 0)
  have η0 := (abs_nonneg _).trans near
  have N0 : (0 : ℝ) < N := by positivity
  let g (ξ : ℝ) := (a' ξ * exp (-(u' * I) * ξ) - a ξ * exp (-(u * I) * ξ)) / ξ * k2 (1 / 2) ξ
  have sub {s s' : ℂ} (p : 0 < s.re) (p' : 0 < s'.re) : _ = arch k1 a s - arch k1 a' s' :=
    integral_sub (dom_k1.integrable_mul m b p) (dom_k1.integrable_mul m' b' p')
  let c := ∫ ξ in Ioi (0 : ℝ), (a ξ - a' ξ) / ξ * k2 1 ξ
  have i : IntegrableOn (fun ξ : ℝ => (a ξ - a' ξ) / ξ * k2 1 ξ) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 (b := (1 : ℂ).re - 4⁻¹) (by norm_num)).const_mul (4 * (d * η))).mono'
      (Measurable.aestronglyMeasurable (by unfold k2; fun_prop)) (by filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with ξ h p using norm_mul_k2_le p h)
  have diff {s s' : ℂ} (p : 0 < s.re) (p' : 0 < s'.re) : arch k1 a s - arch k1 a' s' - c =
      ∫ ξ in Ioi (0 : ℝ), (a' ξ * exp (-s' * ξ) - a ξ * exp (-s * ξ)) / (1 - exp (-2 * ξ)) := by
    rw [← sub p p', ← integral_sub (Integrable.sub' (dom_k1.integrable_mul m b p) (dom_k1.integrable_mul m' b' p')) i]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (p : 0 < ξ) => ?_
    have := ofReal_ne_zero.2 p.ne'
    simp only [k1, k2, neg_one_mul]; field_simp; ring
  have far : ‖arch k1 a y - arch k1 a' y - c‖ ≤ 4 * (d * η) / N := by
    rw [diff (by simp; linarith) (by simp; linarith), ← norm_neg, ← integral_neg]
    refine (norm_integral_decay (σ := y - 4⁻¹) (M := 4 * (d * η)) (by linarith) ?_).trans (by gcongr; linarith)
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with ξ h (p : 0 < ξ)
    have := ofReal_ne_zero.2 p.ne'
    refine le_of_eq_of_le (congr_arg _ ?_) (norm_mul_k2_le (s := y) p h)
    rw [k2]; field_simp; ring
  have line (T : ℝ) : arch k1 a (1 / 2 + (T + u : ℝ) * I) - arch k1 a' (1 / 2 + (T + u' : ℝ) * I) - c = ∫ ξ in Ioi 0, g ξ * exp (-(T * I) * ξ) := by
    rw [diff (by simp) (by simp)]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (p : 0 < ξ) => ?_
    have := ofReal_ne_zero.2 p.ne'
    simp only [g, k2, ofReal_add, neg_add, add_mul, exp_add]; field_simp
  have split (T : ℝ) : dist (drop a y (T + u)) (drop a' y (T + u')) ≤ ‖∫ ξ in Ioi 0, g ξ * exp (-(T * I) * ξ)‖ + 4 * (d * η) / N := by
    grw [← far, ← line, ← norm_sub_le, dist_eq_norm, drop, drop]; exact le_of_eq (congr_arg _ (by ring))
  grw [Finset.sum_le_sum fun _ _ => split _, Finset.sum_add_distrib,
    sum_transform_le (M := 4 * (2 * d * η)) p X (by positivity) (by unfold g k2; fun_prop)]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_of_eq (by field_simp; ring)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with ξ h (p : 0 < ξ)
  refine (norm_mul_k2_le (M := 2 * d * η) p ?_).trans (by norm_num)
  rw [show -(u' * I) * ξ = I * ((u - u') * ξ : ℝ) + -(u * I) * ξ by push_cast; ring, exp_add, ← mul_assoc, ← sub_mul, norm_mul,
    show ‖exp (-(u * I) * ξ)‖ = 1 by simp [norm_exp], mul_one, ← sub_sub_sub_cancel_right _ _ (a' ξ), ← mul_sub_one]
  grw [norm_sub_le, h, norm_mul, b', Real.norm_exp_I_mul_ofReal_sub_one_le, norm_mul, Real.norm_of_nonneg p.le, Real.norm_eq_abs, near]
  linarith

theorem exists_of_net {ι α τ : Type} {s : Finset τ} {A : Finset α} {q : ι → α} {Φ : ι → τ → ℂ} {δ E : ℝ} (ne : s.Nonempty) (mem : ∀ i, q i ∈ A)
    (near : ∀ i j, q i = q j → ∀ T, dist (Φ i T) (Φ j T) ≤ δ) (sum : ∀ i j, ∑ T ∈ s, dist (Φ i T) (Φ j T) ≤ E) (le : #A * E ≤ #s * δ) :
    ∃ T ∈ s, ∃ z, ∀ i, dist (Φ i T) z ≤ 2 * δ := by
  obtain _ | n := isEmpty_or_nonempty ι
  · simpa using ne.exists_mem
  obtain ⟨T, m, h⟩ := Finset.exists_le_of_sum_le ne (f := fun T => ∑ a ∈ A, dist (Φ (q.invFun a) T) (Φ n.some T)) (g := fun _ => δ)
    (by grw [Finset.sum_comm, Finset.sum_le_sum fun _ _ => sum _ _]; simpa)
  refine ⟨T, m, Φ n.some T, fun i => ?_⟩
  grw [← Finset.single_le_sum (fun _ _ => dist_nonneg) (mem i)] at h
  grw [dist_triangle _ (Φ (q.invFun (q i)) T), h, near _ _ (Function.invFun_eq ⟨i, rfl⟩).symm, two_mul]

theorem exists_drop {ι κ : Type} [Fintype κ] {a : ι → ℝ → ℂ} {t : ι → κ → ℝ} {b : ℕ} (o : κ) (m : ∀ i, Measurable (a i)) (bd : ∀ i ξ, ‖a i ξ‖ ≤ d)
    (three : 3 ≤ b) (big : 88 * d ≤ b) (le : ∀ i v, |t i v| ≤ b ^ 2)
    (h : ∀ i j, ∀ η > 0, (∀ v, |t i v - t j v| ≤ η) → ∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖a i ξ - a j ξ‖ ≤ d * η * ξ)
    (far : b ^ (14 * Fintype.card κ + 13) + 1 ≤ y) (X : ℝ) :
    ∃ T ∈ Icc X (X + (b ^ (14 * Fintype.card κ + 13)) ^ 4), ∃ z, ∀ i, dist (drop (a i) y (T + t i o)) z ≤ 2 * (b ^ 10 : ℝ)⁻¹ := by
  classical
  let N := b ^ (14 * Fintype.card κ + 13)
  have b0 : 0 < b := by omega
  have N0 : 0 < N := by positivity
  replace far : N + 1 ≤ y := mod_cast far
  have key {i j η} (p : 0 < η) (k : ∀ v, |t i v - t j v| ≤ η) {N} := sum_drop_le (N := N) (y := y) (m i) (m j) (bd i) (bd j) (k o) (h i j η p k)
  obtain ⟨n, hn, h⟩ := exists_of_net (s := .range (N ^ 2)) (A := Fintype.piFinset fun _ : κ => .Icc (-(b ^ 13 : ℕ) : ℤ) (b ^ 13 : ℕ))
    (q := fun i v => ⌊t i v * b ^ 11⌋) (Φ := fun i n => drop (a i) y (X + n * (N ^ 2 : ℕ) + t i o)) (δ := (b ^ 10 : ℝ)⁻¹) (E := b ^ 3 * N)
    (by simpa using N0.ne') (fun i => by
      refine Fintype.mem_piFinset.2 fun v => ?_
      have := abs_le.1 (show |t i v * b ^ 11| ≤ b ^ 13 by grw [abs_mul, le, abs_of_pos (by positivity), ← pow_add])
      exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using this.1), Int.cast_le.1 ((Int.floor_le _).trans (by simpa using this.2))⟩)
    (fun i j e n => by
      have := key (i := i) (j := j) (η := 1 / b ^ 11) (by positivity) (fun v => by
        have := (Int.abs_sub_lt_one_of_floor_eq_floor (congr_fun e v)).le
        rwa [← sub_mul, abs_mul, abs_of_pos (a := _ ^ _) (by positivity), ← le_div_iff₀ (by positivity)] at this) one_pos
        (by grw [← far]; gcongr; exact N0) (X + n * (N ^ 2 : ℕ))
      simp only [one_pow, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero] at this
      grw [this, show 44 * d ≤ b by linarith [b.cast_nonneg (α := ℝ)]]; exact le_of_eq (by push_cast; field_simp))
    (fun i j => (key (η := b ^ 2 + b ^ 2) (by positivity) (fun v => by grw [abs_sub, le, le]) N0 far X).trans
      (by gcongr ?_ * _; nlinarith [sq_nonneg (b : ℝ)]))
    (by
      have : #(Finset.Icc (-(b ^ 13 : ℕ) : ℤ) (b ^ 13 : ℕ)) ≤ b ^ 14 := by
        have := Nat.mul_le_mul_left (b ^ 13) three
        have := pow_pos b0 13
        rw [Int.card_Icc, pow_succ b 13]; omega
      grw [Fintype.card_piFinset, Finset.prod_const, this, Finset.card_range, Finset.card_univ]
      simp only [N]; push_cast; exact le_of_eq (by field_simp; ring))
  refine ⟨_, ⟨le_add_of_nonneg_right (by positivity), ?_⟩, h⟩
  grw [(Finset.mem_range.1 hn).le]; simp only [N]; push_cast; exact le_of_eq (by ring)

end Automorphic.Conductor
