import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Conductor
open Filter Topology Finset NumberField Local Real
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) {d : ℕ} {f : G → ℂ}

theorem exists_abs_le (h : IsChar d f) : ∃ C ≥ (0 : ℝ), ∀ y ≥ (4 : ℝ), |W.conductor f y| ≤ C * log y := by
  refine ⟨36 * (d * Module.finrank ℚ F) + |W.scale f|, by positivity, fun y four => ?_⟩
  have one : 1 ≤ log y := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
  have := abs_conductor_sub W h (s := y) (R := y) (by simp; linarith) (by linarith) (Complex.norm_of_nonneg (by linarith)).le
  nlinarith [abs_sub_abs_le_abs_sub (W.conductor f y) (W.scale f), abs_nonneg (W.scale f)]

theorem exists_pairs (h : IsChar 2 f) : ∃ C ≥ (0 : ℝ), ∀ {ι : Type} [Fintype ι] (χ θ : ι → G → ℂ), (∀ i, IsChar 1 (χ i)) → (∀ i, IsChar 1 (θ i)) →
    ∀ y ≥ (4 : ℝ), ∀ r, let K g := W.conductor g y
      2 * r * ∑ i, (K (f * χ i) - K (f * θ i) - 2 * (K (χ i) - K (θ i))) +
        ∑ i, ∑ j, (K (χ i * star (χ j)) - K (χ i * star (θ j)) - K (θ i * star (χ j)) + K (θ i * star (θ j))) ≤
          C * (r ^ 2 * log y + Fintype.card ι ^ 2 / y) := by
  obtain ⟨C, max⟩ := W.maximum
  obtain ⟨A₀, p₀, h₀⟩ := exists_abs_le W isChar_one
  obtain ⟨A₁, p₁, h₁⟩ := exists_abs_le W h
  obtain ⟨A₂, p₂, h₂⟩ := exists_abs_le W (h.mul h.star)
  refine ⟨4 * A₀ + 4 * A₁ + A₂ + 8 * |C|, by positivity, fun {ι} _ χ θ a b y four r => ?_⟩
  have one : 1 ≤ log y := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
  have key := max (Bool ⊕ ι ⊕ ι) (Sum.elim (cond · 2 1) 1) (Sum.elim (cond · (star f) 1) (Sum.elim χ θ))
    (Sum.elim (cond · r (-(2 * r))) (Sum.elim 1 (-1))) (by simp [a, b, h.star, isChar_one]) (by simp; ring) y four
  have e (g) : W.scale g + (GaussianFoundations.Zeros.LFun.arch GaussianFoundations.Zeros.LFun.k1 (fun ξ => ∫ x, g x ∂W.μ ξ) y).re = W.conductor g y := rfl
  have s {χ} (k : IsChar 1 χ) : W.conductor (star f * star χ) y = W.conductor (f * χ) y := by rw [← star_mul', conductor_star W (h.mul k)]
  simp only [e] at key
  simp [sum_add_distrib, s (a _), s (b _), conductor_star W (a _), conductor_star W (b _), conductor_star W h, mul_comm _ f, ← mul_sum] at key
  have err : C * (|r| * 2 + 2 * |r| + (Fintype.card ι + Fintype.card ι)) ^ 2 / y ≤ |C| * (8 * (r ^ 2 * log y + Fintype.card ι ^ 2 / y)) := by
    grw [mul_div_assoc, ← one]; gcongr; exacts [le_abs_self C, by field_simp; nlinarith [sq_abs r, sq_nonneg (2 * |r| - Fintype.card ι), sq_nonneg r]]
  have own : -((4 * A₀ + 4 * A₁ + A₂) * log y) ≤ W.conductor (f * star f) y - 4 * W.conductor f y + 4 * W.conductor 1 y := by
    linarith [abs_le.1 (h₀ y four), abs_le.1 (h₁ y four), abs_le.1 (h₂ y four)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left own (sq_nonneg r), (by positivity : 0 ≤ (4 * A₀ + 4 * A₁ + A₂) * (Fintype.card ι ^ 2 / y))]

variable (F) in
theorem eventually_log_le (l : ℕ) : ∀ᶠ B : ℝ in atTop, ∀ 𝔮 ∈ moduli F (B ^ l), log (pnorm 𝔮) ≤ log B ^ 2 := by
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop (l + 1 : ℕ)] with B two le 𝔮 m
  grw [log_le_log (pnorm_pos 𝔮) (show _ ≤ B ^ (l + 1) by grw [(mem_moduli.1 m).2.2, two, pow_succ']), log_pow, le, sq]
  exact log_nonneg (by linarith)

variable [W.HasLocal]

theorem exists_size (h : IsChar 2 f) : ∃ C, ∀ l : ℕ, ∀ᶠ B : ℝ in atTop, ∀ 𝔮 ∈ moduli F (B ^ l), ∀ χ, Twist W 𝔮 B χ →
    |W.conductor (f * χ) (4 : ℝ) - log (pnorm 𝔮)| ≤ C * log B := by
  obtain ⟨C, C0, max⟩ := exists_pairs W h
  obtain ⟨D, D0, cond⟩ := exists_hecke_le W
  refine ⟨2 + 6 * D + 2 * C, fun l => ?_⟩
  filter_upwards [eventually_log_le F l, eventually_ge_atTop 4, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop |W.conductor f (4 : ℝ)|] with B le four one own 𝔮 mem χ ⟨ψ, a, m⟩
  have k : |W.conductor χ (4 : ℝ) - W.conductor 1 (4 : ℝ) - log (pnorm 𝔮) / 2| ≤ D * (2 * log B) := by
    have := cond m a.primitive (within a (by linarith)) (by linarith) le_rfl
    grw [a.modulus, min_le_right, log_mul (by simp) (by linarith), log_le_log four_pos four, ← two_mul] at this; exact this
  have key (r) (e : r ^ 2 = log B ^ 2) : r * (W.conductor (f * χ) (4 : ℝ) - W.conductor f (4 : ℝ) -
      2 * (W.conductor χ (4 : ℝ) - W.conductor 1 (4 : ℝ))) ≤ log B * ((1 + 2 * D + 2 * C) * log B) := by
    have := max (ι := Unit) (fun _ => χ) (fun _ => 1) (fun _ => m.1) (fun _ => isChar_one) 4 le_rfl r
    have u : χ * star χ = 1 := by ext; simp [Complex.mul_conj', m.1.norm_eq]
    simp only [Fintype.sum_unique, u, star_one, mul_one, one_mul, conductor_star W m.1, Fintype.card_unit] at this
    grw [show r ^ 2 * log 4 + (1 : ℕ) ^ 2 / 4 ≤ 4 * log B ^ 2 by grw [log_le_sub_one_of_pos four_pos, e]; push_cast; nlinarith] at this
    linarith [le 𝔮 mem, abs_le.1 k, sq_nonneg (log B), mul_le_mul_of_nonneg_left (le_self_pow₀ one two_ne_zero) D0]
  have hi := le_of_mul_le_mul_left (key _ rfl) (by positivity)
  have lo := le_of_mul_le_mul_left ((neg_mul_comm _ _).ge.trans (key _ (neg_sq _))) (by positivity)
  rw [abs_le] at k own ⊢; constructor <;> linarith

theorem eventually_conductor_twist_sub_le (h : IsChar 2 f) (l : ℕ) : ∀ᶠ B : ℝ in atTop, ∃ bad : Finset (Place F), #bad ≤ B ^ 21 ∧ ∀ 𝔮 ∈ moduli F (B ^ l), 𝔮 ∉ bad →
    ∀ {χ θ}, Twist W 𝔮 B χ → Twist W 𝔮 B θ → W.conductor (f * χ) (exp B) - W.conductor (f * θ) (exp B) ≤ (B ^ 9)⁻¹ := by
  classical
  obtain ⟨C, C0, max⟩ := exists_pairs W h
  obtain ⟨D, D0, cond⟩ := exists_hecke_le W
  obtain ⟨A, A0, count⟩ := card_moduli_le F
  filter_upwards [eventually_log_le F l, eventually_ge_atTop 2, eventually_ge_atTop (C + 1), tendsto_exp_atTop.eventually_ge_atTop 4,
    (isLittleO_pow_log_id_atTop (n := 2)).bound one_half_pos, (Polynomial.tendsto_div_exp_atTop
      ((8 * .X ^ 10 * (.C A * .X ^ l) + 4 * (.C A * .X ^ l) ^ 2) * (.C D * (2 * .X)) + .C C * (.C A * .X ^ l) ^ 2)).eventually_le_const one_pos]
    with B le two big four small tiny
  let K g := W.conductor g (exp B)
  let bad := {𝔮 ∈ moduli F (B ^ l) | ∃ χ θ, Twist W 𝔮 B χ ∧ Twist W 𝔮 B θ ∧ (B ^ 9)⁻¹ < K (f * χ) - K (f * θ)}
  refine ⟨bad, ?_, fun 𝔮 m n χ θ a b => not_lt.1 fun k => n (mem_filter.2 ⟨m, χ, θ, a, b, k⟩)⟩
  choose χ θ a b lt using fun 𝔮 : bad => (mem_filter.1 𝔮.2).2
  let ε := D * (2 * B / exp B)
  have near {χ ψ} (m : W.Matches χ ψ) (p : ψ.Primitive) (w : Within ψ (2 * B)) : |K χ - K 1 - log ψ.𝔪.absNorm / 2| ≤ ε :=
    (cond m p w (by linarith) four).trans (by grw [min_le_left])
  have single {𝔮 χ} : Twist W 𝔮 B χ → |K χ - K 1 - log (pnorm 𝔮) / 2| ≤ ε := fun ⟨ψ, a, m⟩ => by
    simpa only [a.modulus] using near m a.primitive ((within a two).mono (by linarith))
  have double {𝔮 𝔯 : bad} {χ θ} : Twist W 𝔮 B χ → Twist W 𝔯 B θ →
      |K (χ * star θ) - K 1 - log (𝔮.1.asIdeal ⊓ 𝔯.1.asIdeal).absNorm / 2| ≤ ε + if 𝔮 = 𝔯 then B / 4 else 0 := by
    intro ⟨ψ, a, m⟩ ⟨φ, b, n⟩
    have k := matches_mul m (matches_star n)
    have w := (within a two).div (within b two)
    split_ifs with e
    · obtain ⟨ω, p, dvd, t, n, eq⟩ := (ψ * φ⁻¹).exists_primitive
      have mod : (ψ * φ⁻¹).𝔪 = 𝔯.1.asIdeal := by simp [a.modulus, b.modulus, e]
      rw [mod] at dvd eq
      have := near (ψ := ω) ⟨k.1, by filter_upwards [k.2, eventually_cofinite_ne 𝔯.1] with v e n using e.trans (eq _ (v.isCoprime_of_ne _ n)).symm⟩
        p (by rwa [Within, t, n])
      rw [norm_of_nonneg (sq_nonneg _), id, norm_of_nonneg (by positivity)] at small
      rw [e, inf_idem]; rw [abs_le] at this ⊢
      constructor <;> linarith [log_natCast_nonneg ω.𝔪.absNorm, le _ (mem_filter.1 𝔯.2).1,
        log_le_log (absNorm_pos ω.ne_bot) (absNorm_le_of_dvd 𝔯.1.ne_bot (Ideal.dvd_iff_le.2 dvd))]
    · simpa [a.modulus, b.modulus] using near k (primitive_mul a.primitive (primitive_inv b.primitive)
        (by simpa [a.modulus, b.modulus] using 𝔮.1.isCoprime_of_ne _ (Subtype.val_injective.ne e))) w
  have key := max χ θ (fun i => (a i).choose_spec.2.1) (fun i => (b i).choose_spec.2.1) _ four (B ^ 10)
  replace key : 2 * B ^ 10 * ∑ _ : bad, ((B ^ 9)⁻¹ - 4 * ε) + ∑ i : bad, ∑ j : bad, -4 * (ε + if i = j then B / 4 else 0) ≤ _ := le_trans (by
    gcongr _ * ∑ _, ?_ + ∑ _, ∑ _, ?_ with i _ i _ j _
    · linarith [lt i, abs_le.1 (single (a i)), abs_le.1 (single (b i))]
    · linarith [abs_le.1 (double (a i) (a j)), abs_le.1 (double (a i) (b j)), abs_le.1 (double (b i) (a j)), abs_le.1 (double (b i) (b j))]) key
  simp only [← mul_sum, sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, log_exp] at key
  have few : (#bad : ℝ) ≤ A * B ^ l := by grw [← count _ (by positivity)]; gcongr; exact filter_subset _ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at tiny
  grw [← few] at tiny
  refine le_of_mul_le_mul_left (a := B) (le_trans ?_ (mul_le_mul_of_nonneg_right big (by positivity))) (by positivity)
  have e : B ^ 10 * (B ^ 9)⁻¹ = B := by field_simp
  simp only [ε] at key
  linear_combination key + tiny - 2 * #bad * e + one_le_pow₀ (n := 21) (one_le_two.trans two)

end Automorphic.Conductor
