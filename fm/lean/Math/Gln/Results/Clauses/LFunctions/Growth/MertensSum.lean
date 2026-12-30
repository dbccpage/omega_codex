import Gln.Results.Clauses.LFunctions.Growth.AnalyticSteps

set_option autoImplicit false

open Complex Filter Asymptotics Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace MainClauses.ArithmeticGeometry.Growth

lemma mertens_log_limit (g : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0) (hg : ContinuousOn g (Set.Ioi 1))
    (h : Tendsto (fun σ => exp (g σ)) (𝓝[>] 1) (𝓝 c)) : ∃ w, Tendsto g (𝓝[>] 1) (𝓝 w) := by
  have h1 : Tendsto (fun σ => exp (g σ) / c) (𝓝[>] 1) (𝓝 1) := by
    have := h.div_const c
    rwa [div_self hc] at this
  have h2 : ∀ᶠ σ in 𝓝[>] (1 : ℝ), exp (g σ) / c ∈ slitPlane :=
    h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  have hu1 : (1 : ℝ) < u := hu
  have hg' : ContinuousOn g (Set.Ioo 1 u) := hg.mono fun _ hx => hx.1
  have hk : ContinuousOn (fun σ => g σ - Complex.log (exp (g σ) / c)) (Set.Ioo 1 u) :=
    hg'.sub ((hg'.cexp.div_const c).clog fun x hx => hs hx)
  have hsub : ((fun σ => g σ - Complex.log (exp (g σ) / c)) '' Set.Ioo 1 u).Subsingleton := by
    refine (Set.countable_singleton c).preimage_cexp.isTotallyDisconnected _ ?_ (isPreconnected_Ioo.image _ hk)
    rintro _ ⟨σ, -, rfl⟩
    have he := exp_ne_zero (g σ)
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [exp_sub, exp_log (div_ne_zero he hc)]
    field_simp
  have hm : (1 + u) / 2 ∈ Set.Ioo 1 u := ⟨by linarith, by linarith⟩
  refine ⟨_, ((h1.clog one_mem_slitPlane).const_add
    (g ((1 + u) / 2) - Complex.log (exp (g ((1 + u) / 2)) / c))).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu1] with σ hσ
  have := hsub (Set.mem_image_of_mem _ hm) (Set.mem_image_of_mem _ hσ)
  rw [this]; ring

lemma mertens_residueClass : residueClass (1 : ZMod 1) = fun n => vonMangoldt n := by
  ext n
  have h : n ∈ {n : ℕ | (n : ZMod 1) = 1} := Subsingleton.elim (n : ZMod 1) 1
  exact Set.indicator_of_mem h (fun n : ℕ => vonMangoldt n)

lemma mertens_vonMangoldt : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    ∃ S : ℝ, HasSum (fun n : ℕ => vonMangoldt n / (n : ℝ) ^ σ) S ∧ S ≤ 1 / (σ - 1) + C := by
  have hcont : ContinuousOn (fun x : ℝ => LFunctionResidueClassAux (1 : ZMod 1) x) (Set.Icc 1 2) :=
    (continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp continuous_ofReal.continuousOn fun x hx => by
      simpa using hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, (norm_nonneg _).trans (hC 1 ⟨le_rfl, one_le_two⟩), fun σ h1 h2 => ?_⟩
  have hre : 1 < (σ : ℂ).re := by simpa using h1
  have hs := (LSeriesSummable_vonMangoldt hre).hasSum
  have hs' := Complex.hasSum_re hs
  refine ⟨(LSeries (fun n => (vonMangoldt n : ℂ)) σ).re, ?_, ?_⟩
  · convert hs' using 2 with n
    rw [LSeries.term_of_ne_zero' (by exact_mod_cast (by linarith : σ ≠ 0))]
    rw [← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg _), ← ofReal_div, ofReal_re]
    rfl
  · have he := eqOn_LFunctionResidueClassAux (isUnit_one : IsUnit (1 : ZMod 1)) hre
    have hb := hC σ ⟨h1.le, h2⟩
    rw [he, mertens_residueClass] at hb
    have := (re_le_norm _).trans hb
    have e : (((Nat.totient 1 : ℕ) : ℂ)⁻¹ / ((σ : ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by
      simp
    simp only [e, sub_re, ofReal_re] at this
    linarith

lemma mertens_nonprime : Summable fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
  have := summable_residueClass_non_primes_div (1 : ZMod 1)
  rwa [mertens_residueClass] at this

lemma mertens_weight (x n : ℕ) (hx : 1 ≤ Real.log x) (hn : IsPrimePow n) :
    |(if n ≤ x ∧ n.Prime then 1 / (n : ℝ) else 0) - 1 / (n : ℝ) ^ (1 + 1 / Real.log x)| ≤
      2 / Real.log x * (vonMangoldt n / (n : ℝ) ^ (1 + 1 / Real.log x)) +
        2 * ((if n.Prime then 0 else vonMangoldt n) / (n : ℝ)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn.one_lt
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log x := by linarith
  have hx0 : (0 : ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp at hL
    · exact_mod_cast h
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1.le
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log n / Real.log x := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hp : (n : ℝ) ^ (1 + 1 / Real.log x) = n * Real.exp t := by
    rw [Real.rpow_add hn0, Real.rpow_one, Real.rpow_def_of_pos hn0, ht, mul_one_div]
  have he := Real.exp_pos t
  rw [hp]
  by_cases hpr : n.Prime
  · have e : 2 / Real.log x * (vonMangoldt n / (n * Real.exp t)) = 2 * t / (n * Real.exp t) := by
      rw [vonMangoldt_apply_prime hpr]
      generalize (n : ℝ) * Real.exp t = y
      rw [ht]; ring
    rw [e, ite_eq_left hpr, zero_div, mul_zero, add_zero]
    by_cases hle : n ≤ x
    · have ht1 : t ≤ 1 := by
        rw [ht, div_le_one hL]
        exact Real.log_le_log hn0 (by exact_mod_cast hle)
      have h3 := Real.abs_exp_sub_one_le (x := t) (by rwa [abs_of_nonneg ht0])
      rw [abs_of_nonneg ht0] at h3
      have e2 : 1 / (n : ℝ) - 1 / (n * Real.exp t) = (Real.exp t - 1) / (n * Real.exp t) := by
        field_simp
      rw [ite_eq_left ⟨hle, hpr⟩, e2, abs_div, abs_of_pos (mul_pos hn0 he)]
      exact div_le_div_of_nonneg_right h3 (mul_pos hn0 he).le
    · have ht1 : 1 ≤ t := by
        rw [ht, one_le_div hL]
        exact Real.log_le_log hx0 (by exact_mod_cast (not_le.1 hle).le)
      rw [ite_eq_right fun h => hle h.1, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hn0 he).le
  · rw [ite_eq_right fun h => hpr h.2, ite_eq_right hpr, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have h2 : 1 / 2 ≤ vonMangoldt n := by
      rw [vonMangoldt_apply, ite_eq_left hn]
      have h5 : Real.log 2 ≤ Real.log (n.minFac) :=
        Real.log_le_log two_pos (by exact_mod_cast (Nat.minFac_prime hn.ne_one).two_le)
      have := Real.log_two_gt_d9
      linarith
    have h0 : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have h3 : 0 ≤ 2 / Real.log x * (vonMangoldt n / (n * Real.exp t)) := by positivity
    have h4 : 1 / (n * Real.exp t) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn0 (le_mul_of_one_le_right hn0.le (Real.one_le_exp ht0))
    have h6 : 1 / (n : ℝ) ≤ 2 * (vonMangoldt n / n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    linarith

lemma mertens_compare (b : ℕ → ℂ) (d : ℝ) (h0 : ∀ n, ¬IsPrimePow n → b n = 0) (hd : ∀ n, ‖b n‖ ≤ d) :
    ∃ K : ℝ, ∀ x : ℕ, 1 ≤ Real.log x →
      ‖∑ p ∈ Finset.Iic x with p.Prime, b p / p - LSeries b ((1 + 1 / Real.log x : ℝ) : ℂ)‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := mertens_vonMangoldt
  obtain ⟨N, hN⟩ := mertens_nonprime
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
  refine ⟨d * (2 + 2 * C + 2 * N), fun x hx => ?_⟩
  have hL : 0 < Real.log x := by linarith
  have hi0 : 0 < 1 / Real.log x := by positivity
  have hi1 : 1 / Real.log x ≤ 1 := by rwa [div_le_one hL]
  have hw := fun n => mertens_weight x n hx
  obtain ⟨S, hS, hSle⟩ := hC (1 + 1 / Real.log x) (by linarith) (by linarith)
  rw [add_sub_cancel_left, one_div_one_div] at hSle
  have hσ1 : 1 < 1 + 1 / Real.log x := by linarith
  generalize 1 + 1 / Real.log x = σ at hw hS hσ1 ⊢
  have h1 : HasSum (fun n : ℕ => if n ≤ x ∧ n.Prime then b n / n else 0)
      (∑ p ∈ Finset.Iic x with p.Prime, b p / p) := by
    have : HasSum (fun n : ℕ => if n ≤ x ∧ n.Prime then b n / n else 0)
        (∑ n ∈ Finset.Iic x with n.Prime, if n ≤ x ∧ n.Prime then b n / n else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right (by simpa using hn)
    rwa [Finset.sum_congr rfl fun n hn => ite_eq_left (by simpa using hn)] at this
  have h2 := (LSeriesSummable_of_bounded_of_one_lt_real (fun n _ => hd n) hσ1).hasSum
  have h3 := ((hS.mul_left (2 / Real.log x)).add (hN.mul_left 2)).mul_left d
  refine ((h1.sub h2).norm_le_of_bounded h3 fun n => ?_).trans ?_
  · rw [LSeries.term_of_ne_zero' (by exact_mod_cast (by linarith : σ ≠ 0))]
    by_cases hn : IsPrimePow n
    · have e : (if n ≤ x ∧ n.Prime then b n / n else 0) - b n / (n : ℂ) ^ (σ : ℂ) =
          b n * (((if n ≤ x ∧ n.Prime then 1 / (n : ℝ) else 0) - 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [ofReal_sub, ofReal_div 1 (_ ^ σ), ofReal_cpow (Nat.cast_nonneg _)]
        split_ifs <;> push_cast <;> ring
      rw [e, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hd n) (hw n hn) (abs_nonneg _) hd0
    · rw [h0 n hn, vonMangoldt_eq_zero_iff.2 hn]
      simp
  · refine mul_le_mul_of_nonneg_left ?_ hd0
    have h4 : 2 / Real.log x * S ≤ 2 / Real.log x * (Real.log x + C) :=
      mul_le_mul_of_nonneg_left hSle (by positivity)
    have h5 : 2 / Real.log x * (Real.log x + C) = 2 + 2 * (1 / Real.log x * C) := by
      field_simp
    have h6 : 1 / Real.log x * C ≤ C := mul_le_of_le_one_left hC0 hi1
    linarith

lemma mertens_finite (b b' : ℕ → ℂ) (h : ∀ᶠ p : Nat.Primes in cofinite, b' p = b p) :
    ∃ K : ℝ, ∀ x : ℕ,
      ‖∑ p ∈ Finset.Iic x with p.Prime, b' p / p - ∑ p ∈ Finset.Iic x with p.Prime, b p / p‖ ≤ K := by
  have hf : {p : Nat.Primes | ¬ b' p = b p}.Finite := eventually_cofinite.1 h
  have hs : Summable fun n : ℕ => ‖if n.Prime then b' n / n - b n / n else 0‖ := by
    refine summable_of_hasFiniteSupport ((hf.image fun p : Nat.Primes => (p : ℕ)).subset fun n hn => ?_)
    by_cases hp : n.Prime
    · refine ⟨⟨n, hp⟩, fun e => hn ?_, rfl⟩
      have e' : b' n = b n := e
      simp [e']
    · exact absurd (by simp [hp]) hn
  refine ⟨_, fun x => le_trans ?_ (hs.sum_le_tsum (Finset.Iic x) fun _ _ => norm_nonneg _)⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  exact norm_sum_le _ _

theorem mertens : St_mertens := by
  intro b d n c h0 hd hc hlim b' hb'
  have hab : LSeries.abscissaOfAbsConv b ≤ 1 := LSeries.abscissaOfAbsConv_le_of_le_const ⟨d, fun n _ => hd n⟩
  have hc1 : ContinuousOn (fun σ : ℝ => LSeries b σ) (Set.Ioi 1) :=
    (LSeries_differentiableOn b).continuousOn.comp continuous_ofReal.continuousOn fun σ hσ =>
      lt_of_le_of_lt hab (by
        have : (1 : ℝ) < σ := hσ
        rw [ofReal_re]; exact_mod_cast this)
  have hc2 : ContinuousOn (fun σ : ℝ => Real.log (σ - 1)) (Set.Ioi 1) :=
    (continuousOn_id.sub continuousOn_const).log fun σ hσ => sub_ne_zero.2 (ne_of_gt hσ)
  obtain ⟨w, hw⟩ := mertens_log_limit (fun σ => LSeries b σ + n * (Real.log (σ - 1) : ℝ)) c hc
    (hc1.add (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hc2))) (hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have : (0 : ℝ) < σ - 1 := sub_pos.2 hσ
      rw [exp_add, exp_nat_mul, ← ofReal_exp, Real.exp_log this, mul_comm]
      push_cast; rfl))
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log x := hlog.eventually_ge_atTop 1
  have hσ : Tendsto (fun x : ℕ => 1 + 1 / Real.log x) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hlog.const_div_atTop 1).const_add 1
      rwa [add_zero] at this
    · filter_upwards [hev] with x hx
      have : 0 < 1 / Real.log x := by positivity
      exact Set.mem_Ioi.2 (by linarith)
  have o1 := (hw.comp hσ).isBigO_one ℝ
  obtain ⟨K, hK⟩ := mertens_compare b d h0 hd
  obtain ⟨K', hK'⟩ := mertens_finite b b' hb'
  have o2 : (fun x : ℕ => ∑ p ∈ Finset.Iic x with p.Prime, b p / p -
      LSeries b ((1 + 1 / Real.log x : ℝ) : ℂ)) =O[atTop] fun _ => (1 : ℝ) :=
    IsBigO.of_bound K (by filter_upwards [hev] with x hx; simpa only [norm_one, mul_one] using hK x hx)
  have o3 : (fun x : ℕ => ∑ p ∈ Finset.Iic x with p.Prime, b' p / p -
      ∑ p ∈ Finset.Iic x with p.Prime, b p / p) =O[atTop] fun _ => (1 : ℝ) :=
    IsBigO.of_bound K' (Eventually.of_forall fun x => by simpa only [norm_one, mul_one] using hK' x)
  refine ((o3.add o2).add o1).congr_left fun x => ?_
  simp only [Function.comp_apply]
  rw [add_sub_cancel_left, one_div, Real.log_inv, ofReal_neg]
  ring

end MainClauses.ArithmeticGeometry.Growth
