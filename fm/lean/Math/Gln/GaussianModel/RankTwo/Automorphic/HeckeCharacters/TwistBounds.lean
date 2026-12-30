import Gln.GaussianModel.RankTwo.Automorphic.Twists.LindelofBound
import Gln.GaussianModel.RankTwo.Automorphic.Twists.RieszMeans
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic

noncomputable section
namespace Automorphic.Abelian
open Complex Finset Filter GaussianFoundations.Zeros.LFun ComplexConjugate Twists Conductor
open scoped Real
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] {ε : ℝ}

theorem finite_right (d : ℕ) (p : 0 < ε) (o : ε ≤ 1) : ∃ C ≥ 0, ∀ {a r Λ}, Completed a r 0 Λ → (∀ ξ, ‖a ξ‖ ≤ d) → ∀ s : ℂ, s.re = 3 / 4 →
    ‖finite a r Λ s‖ ≤ C * rexp (ε * |r|) * (1 + |s.im|) := by
  obtain ⟨C, one, conv⟩ := convexity d
  obtain ⟨k, big⟩ := pow_unbounded_of_one_lt (12 * d : ℝ) one_lt_two
  have two : (2 : ℝ) ≤ (k + 2 : ℕ) := by simp
  obtain ⟨A, _, lin⟩ := lindelof (σ := 1 / 2) (σ' := 3 / 4) (R := (k + 2 : ℕ)) (η := ε / 6) (by norm_num) (by linarith) (by positivity) (600 * d + 1)
  refine ⟨A * C ^ (ε / 6), by positivity, fun {a r Λ} h b s m => ?_⟩
  have q : 1 ≤ C * rexp (6 * |r|) := one_le_mul_of_one_le_of_one_le one (by simp)
  refine (lin (finite a r Λ) _ q (fun s l => (differentiable_finite h b (by linarith [l.out])).differentiableWithinAt)
    (fun s l => ⟨div_ne_zero (fun z => l.ne' (h.riemann s z)) (exp_ne_zero _), ?_⟩) (fun s l => ?_) s ⟨m.ge, by linarith⟩).trans ?_
  · grw [conv h b s (by linarith), mul_pow _ (1 + _), ← le_self_pow₀ q (by simp)]; gcongr <;> simp
  · have : ‖LSeries (logCoeff a) s‖ ≤ 1 / 4 := (norm_logSeries b k l).trans ((div_le_iff₀ (by positivity)).2 (by linarith))
    grw [finite_eq h (by linarith), norm_exp_sub_one_le] <;> linarith
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← mul_assoc, ← mul_assoc]
  gcongr _ * rexp ?_ * ?_
  exacts [by linarith, Real.rpow_le_self_of_one_le (by simp) (by linarith)]

theorem finite_left (d : ℕ) (p : 0 < ε) (o : ε ≤ 1) : ∃ A : ℕ, ∃ C ≥ 0, ∀ {a r Λ}, Completed a r 0 Λ → (∀ ξ, ‖a ξ‖ ≤ d) → ∀ s : ℂ, s.re = 1 / 4 →
    ‖finite a r Λ s‖ ≤ C * rexp ((1 / 2 + ε) * |r|) * (1 + |s.im|) ^ A := by
  obtain ⟨C, _, le⟩ := finite_right d p o
  refine ⟨300 * d + 1, C * 7 ^ (300 * d), by positivity, fun {a r Λ} h b s m => ?_⟩
  obtain ⟨u, n, symm⟩ := h.symm
  have : ‖finite a r Λ s‖ = ‖finite a r Λ (s + (1 / 2 : ℝ))‖ * rexp (arch k0 a (s + (1 / 2 : ℝ)) - arch k0 a s).re * rexp (1 / 2 * r) := by
    rw [finite, finite, symm s, show 1 - conj s = s + (1 / 2 : ℝ) by apply Complex.ext <;> norm_num [m]]
    simp [n, norm_exp, mul_add, Real.exp_add, Real.exp_sub]; field_simp
  grw [this, le h b _ (by norm_num [m]), re_le_norm, exp_norm_arch_zero_sub_le h.measurable b (by norm_num [m]) (by norm_num), show 1 / 2 * r ≤ 1 / 2 * |r| by simp [le_abs_self]]
  simp only [add_im, ofReal_im, add_zero, mul_pow, add_mul _ ε, Real.exp_add, pow_succ]
  generalize 300 * d = k; linarith

theorem exists_scale_le (W : Weil F G) [W.HasLocal] {χ} (h : IsChar 1 χ) (p : 0 < ε) : ∃ C : ℝ, ∀ {θ ψ} {R : ℝ}, W.Matches θ ψ → ψ.Primitive → Within ψ R → 2 ≤ R →
    |W.scale (χ * θ)| ≤ (1 / 2 + ε) * Real.log ψ.𝔪.absNorm + C * R.log := by
  obtain ⟨M, max⟩ := W.maximum
  obtain ⟨K, e⟩ : ∃ K : _ → ℝ, ∀ g, W.conductor g (4 : ℝ) = K g := ⟨_, fun _ => rfl⟩
  have key (r : ℝ) : ∃ C, ∀ {θ}, IsChar 1 θ → r * (K (χ * θ) - (1 + r) * (K θ - K 1)) ≤ ε * C := by
    refine ⟨(M * (1 + |r| + |-1 - r|) ^ 2 / 8 + (1 + r) * K χ - K 1) / ε, fun {θ} k => ?_⟩
    have := max (Fin 3) 1 ![star χ, θ, 1] ![1, r, -1 - r] (by simp [Fin.forall_fin_succ, h.star, k, isChar_one]) (by simp [Fin.sum_univ_three]) 4 le_rfl
    have s {χ} (k : IsChar 1 χ) : K (star χ) = K χ := by simp only [← e, conductor_star W k]
    have o {χ : G → ℂ} (k : IsChar 1 χ) : χ * star χ = 1 := by ext; simp [mul_conj', k.norm_eq]
    unfold LGroup.conductor LGroup.terms at e
    simp only [e] at this
    simp [Fin.sum_univ_three, s h, s k, mul_comm _ χ, o h, o k, show K (star χ * star θ) = K (χ * θ) by rw [← star_mul', s (h.mul k)]] at this
    rw [mul_div_cancel₀ _ p.ne']; linarith
  obtain ⟨A, a⟩ := key ε
  obtain ⟨B, b⟩ := key (-ε)
  obtain ⟨C, _, hecke⟩ := exists_hecke_le W
  refine ⟨2 * (|A| + |B|) + (1 + ε) * 3 * C + 72 * Module.finrank ℚ F, fun {θ ψ R} m prim w two => ?_⟩
  have l := Real.log_le_log two_pos two
  have four : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
  have n := Real.log_natCast_nonneg ψ.𝔪.absNorm
  have u := (hecke m prim w two le_rfl).trans (c := C * (3 * R.log)) (by gcongr; grw [min_le_right, Real.log_mul (by simp) (by positivity)]; linarith)
  have v := (abs_conductor_sub W (h.mul m.1) (s := (4 : ℝ)) (R := 4) (by norm_num) (by norm_num) (by simp)).trans (c := 72 * Module.finrank ℚ F * R.log)
    (by grw [four, l]; simp; linarith)
  simp only [e, abs_le] at u v ⊢
  replace a := le_of_mul_le_mul_left (a m.1) p
  replace b := le_of_mul_le_mul_left ((neg_mul_comm ..).ge.trans (b m.1)) p
  have := le_mul_of_one_le_right (a := |A| + |B|) (b := 2 * R.log) (by positivity) (by linarith [Real.log_two_gt_d9])
  constructor <;> linarith [mul_le_mul_of_nonneg_left u.2 p.le, mul_nonneg p.le n, le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B]

theorem exists_factors_le (d : ℕ) (p : 0 < ε) : ∃ C, ∀ {δ : ℕ → ℂ} {m : ℕ}, m ≠ 0 → (∀ n, ‖δ n‖ ≤ d) → (∀ n, δ n ≠ 0 → ∃ p ∈ m.primeFactors, ∃ j, p ^ j = n) →
    ∀ s : ℂ, 1 / 8 ≤ s.re → LSeriesSummable δ s ∧ ‖LSeries δ s‖ ≤ C + ε * Real.log m := by
  obtain ⟨K, sum⟩ := (summable_geometric_of_lt_one (r := (2 ^ (1 / 8 : ℝ))⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by simp)))).mul_left (d : ℝ)
  have pos := sum.nonneg fun _ => by positivity
  obtain ⟨P, big⟩ := eventually_atTop.1 (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_ge_atTop K)
  refine ⟨P * K, fun {δ m} z le h s l => ?_⟩
  suffices k : ∀ S, ∑ n ∈ S, ‖LSeries.term δ s n‖ ≤ P * K + ε * Real.log m from
    have t := summable_of_sum_le (fun _ => norm_nonneg _) k; ⟨t.of_norm, (norm_tsum_le_tsum_norm t).trans (t.tsum_le_of_sum_le k)⟩
  intro S
  choose! q mem j e using h
  calc _ ≤ ∑ n ∈ (m.primeFactors ×ˢ S.image j).image fun x => x.1 ^ x.2, ‖LSeries.term δ s n‖ := by
        rw [← sum_filter_of_ne (p := (δ · ≠ 0)) (by simp +contextual [LSeries.term])]
        exact sum_le_sum_of_subset_of_nonneg (fun n i => have ⟨i, z⟩ := mem_filter.1 i; mem_image.2 ⟨(q n, j n), mem_product.2 ⟨mem n z, mem_image_of_mem _ i⟩, e n z⟩) (by simp)
    _ ≤ ∑ p ∈ m.primeFactors, K := by
        refine (sum_image_le_of_nonneg (by simp)).trans ?_
        rw [sum_product]
        refine sum_le_sum fun p i => le_trans (sum_le_sum fun j _ => ?_) (sum_le_hasSum _ (fun _ _ => by positivity) sum)
        have two := (Nat.prime_of_mem_primeFactors i).two_le
        rw [LSeries.norm_term_eq, ite_eq_right (by positivity), inv_pow, ← div_eq_mul_inv, Real.rpow_pow_comm two_pos.le]
        gcongr ?_ / ?_; exact le _
        grw [Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) l]; push_cast; gcongr; exact mod_cast two
    _ ≤ ∑ p ∈ m.primeFactors, ((if p ∈ range P then K else 0) + ε * Real.log p) := sum_le_sum fun q _ => by
        split_ifs with i; exacts [le_add_of_nonneg_right (by positivity), by simpa using big q (by simpa using i)]
    _ ≤ _ := by
        rw [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, ← mul_sum, ← Real.log_prod fun _ i => mod_cast (Nat.pos_of_mem_primeFactors i).ne', ← Nat.cast_prod]
        gcongr
        exacts [(card_le_card inter_subset_right).trans (by simp), mod_cast prod_pos fun _ => Nat.pos_of_mem_primeFactors, Nat.le_of_dvd z.pos m.prod_primeFactors_dvd]

variable (F) in
theorem exists_sum_le (A : ℕ) : ∃ C ≥ 0, ∀ {b L} {M : ℝ}, Sums b L → b ⊥ = 0 → Slow L (1 / 4) 2 → (∀ s : ℂ, s.re = 1 / 4 → ‖L s‖ ≤ M * (1 + |s.im|) ^ A) → ∀ x,
    ‖∑ 𝔫 ∈ ideals F (rexp (x + 1)), b 𝔫 * bump (2 * (x - Real.log 𝔫.absNorm))‖ ≤ C * (M * rexp (x / 4)) := by
  obtain ⟨C, c, sq⟩ := smear_sq_le A
  refine ⟨√(C * π) * 2 ^ A, by positivity, fun {b L M} h z slow le x => ?_⟩
  have : 0 ≤ M := by simpa using (norm_nonneg _).trans (le (1 / 4) (by simp))
  have k := hasSum_smear (f := fun w => L (0 + (2 : ℝ) * w)) (σ := 1) (c := b) (x := fun 𝔫 => 2 * Real.log 𝔫.absNorm) (by simp) le_rfl
    (fun w r => (h _ (by simp [r])).congr_fun fun 𝔫 => by
      by_cases n : 𝔫 = ⊥; simp [n, z]
      rw [div_cpow n]; push_cast; ring_nf) (2 * x)
  simp only [← mul_sub] at k
  rw [(hasSum_sum_of_ne_finset_zero fun 𝔫 m => ?_).unique k, ← (slow.comp (a' := 1 / 8) (b' := 1) one_le_two 0 (by norm_num) (by simp)).shift (by norm_num) (by norm_num) le_rfl]
  · refine le_of_sq_le_sq ((sq _ _ _ (fun _ => 2 ^ A * (M * rexp (x / 4))) (by norm_num) (integrable_inv_one_add_sq.const_mul _) fun t => ?_).trans_eq ?_) (by positivity)
    · grw [le _ (by norm_num), show 1 + |(0 + (2 : ℝ) * ((1 / 8 : ℝ) + t * I)).im| ≤ 2 * (1 + |t|) by simp; linarith, mul_pow, show 1 / 8 * (2 * x) = x / 4 by ring]; linarith
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq, mul_assoc, mul_pow √_, Real.sq_sqrt (by positivity)]; ring
  by_cases n : 𝔫 = ⊥; simp [n, z]
  have := Real.log_lt_log (Real.exp_pos _) (not_le.1 fun l => m (mem_ideals.2 ⟨n, l⟩))
  rw [bump_eq_zero (le_abs'.2 (.inl (by rw [Real.log_exp] at this; linarith)))]; simp

end Automorphic.Abelian
