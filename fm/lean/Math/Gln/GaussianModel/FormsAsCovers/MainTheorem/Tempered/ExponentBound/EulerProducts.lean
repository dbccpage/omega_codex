import Mathlib

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex Filter Topology Finset
open scoped Classical ComplexOrder

local notation "Place" E:max => IsDedekindDomain.HeightOneSpectrum (𝓞 E)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {σ : ℝ} {s : ℂ} {a : Place E → ℂ}

abbrev PlaceNorm₄ (v : Place E) : ℕ := v.asIdeal.absNorm

theorem one_lt (v : Place E) : 1 < PlaceNorm₄ v := NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem exists_below (v : Place E) : ∃ p k : ℕ, p.Prime ∧ (p : 𝓞 E) ∈ v.asIdeal ∧ PlaceNorm₄ v = p ^ (k + 1) := by
  obtain ⟨p, k, pos, m, pr, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨p, k - 1, pr, m, by rwa [Nat.sub_add_cancel pos]⟩

theorem card_le {T : Finset (Place E)} {p : ℕ} (h : ∀ v ∈ T, (PlaceNorm₄ v).minFac = p) : #T ≤ finrank ℚ E := by
  have key v (m : v ∈ T) : 1 < p ∧ p ≤ PlaceNorm₄ v ∧ (p : 𝓞 E) ∈ v.asIdeal := by
    obtain ⟨q, k, pr, on, e⟩ := exists_below v
    rw [← h v m, e, pr.pow_minFac (by simp)]; exact ⟨pr.one_lt, Nat.le_self_pow (by simp) _, on⟩
  obtain rfl | ⟨v, m⟩ := T.eq_empty_or_nonempty
  · simp
  have one := (key v m).1
  have : ∏ v ∈ T, v.asIdeal ∣ .span {(p : 𝓞 E)} := prod_dvd_of_coprime (fun a _ b _ => a.isCoprime_of_ne b) fun v m => Ideal.dvd_span_singleton.2 (key v m).2.2
  replace this := map_dvd Ideal.absNorm this
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at this
  exact (Nat.pow_le_pow_iff_right one).1 ((pow_card_le_prod _ _ _ fun v m => (key v m).2.1).trans (Nat.le_of_dvd (by positivity) this))

theorem sum_below (h : 1 < σ) (S : Finset (Place E)) : ∑ v ∈ S, (((PlaceNorm₄ v).minFac : ℝ) ^ σ)⁻¹ ≤ finrank ℚ E * ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ := by
  grw [sum_comp (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) fun v => (PlaceNorm₄ v).minFac,
    ← (Real.summable_nat_rpow_inv.2 h).sum_le_tsum (S.image fun v => (PlaceNorm₄ v).minFac) fun _ _ => by positivity, mul_sum]
  exact sum_le_sum fun p _ => by grw [nsmul_eq_mul, card_le (p := p) (by simp)]

theorem sum_norms (h : 1 < σ) (S : Finset (Place E)) : ∑ v ∈ S, ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ ≤ finrank ℚ E * ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ :=
  (sum_below h S).trans' (sum_le_sum fun v _ => by have := (PlaceNorm₄ v).minFac_pos; gcongr; exact Nat.minFac_le (one_lt v).le)

theorem summable_norms (h : 1 < σ) : Summable fun v : Place E => ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ := summable_of_sum_le (fun _ => by positivity) (sum_norms h)

theorem finite_norm (p : ℕ) : {v : Place E | PlaceNorm₄ v = p}.Finite := (Ideal.finite_setOfPred_absNorm_eq p).preimage fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext

theorem tendsto_norm : Tendsto (PlaceNorm₄ (E := E)) cofinite cofinite := .cofinite_of_finite_preimage_singleton finite_norm

theorem norm_under_dvd [Algebra K E] (w : Place E) : PlaceNorm₄ (w.under (𝓞 K)) ∣ PlaceNorm₄ w :=
  AddSubgroup.card_dvd_of_injective (Ideal.quotientMap w.asIdeal (algebraMap (𝓞 K) _) le_rfl).toAddMonoidHom Ideal.quotientMap_injective

theorem norm_under [Algebra K E] {w : Place E} (h : (PlaceNorm₄ w).Prime) : PlaceNorm₄ (w.under (𝓞 K)) = PlaceNorm₄ w := (h.eq_one_or_self_of_dvd _ (norm_under_dvd w)).resolve_left (one_lt _).ne'

theorem norm_term (x : ℂ) (v : Place E) : ‖x / (PlaceNorm₄ v : ℂ) ^ s‖ = ‖x‖ * ((PlaceNorm₄ v : ℝ) ^ s.re)⁻¹ := by rw [norm_div, norm_natCast_cpow_of_pos (one_lt v).le]; rfl

theorem term_le (x : ℂ) (v : Place E) (h : σ ≤ s.re) : ‖x / (PlaceNorm₄ v : ℂ) ^ s‖ ≤ ‖x‖ * ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ := by
  have : (1 : ℝ) ≤ PlaceNorm₄ v := mod_cast (one_lt v).le
  rw [norm_term]; gcongr

@[fun_prop] theorem differentiable_term (x : ℂ) (v : Place E) : Differentiable ℂ fun s : ℂ => x / (PlaceNorm₄ v : ℂ) ^ s :=
  have ne : (PlaceNorm₄ v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt v).ne_bot
  (differentiable_const x).div (differentiable_id.const_cpow (.inl ne)) fun _ => cpow_ne_zero_iff.2 (.inl ne)

def Hol (H : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ H s

theorem hol_of {H : ℂ → ℂ} (h : ∀ σ > 1 / 2, DifferentiableOn ℂ H {s | σ < s.re}) : Hol H := fun _ l =>
  let ⟨σ, a, b⟩ := exists_between l; (h σ a).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds b)

theorem exists_thin {A} (bound : ∀ v, ‖a v‖ ≤ A) (zero : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → a v = 0) :
    ∃ H, Hol H ∧ ∀ s : ℂ, 1 < s.re → HasSum (fun v => a v / (PlaceNorm₄ v : ℂ) ^ s) (H s) := by
  have sum {σ : ℝ} (h : 1 / 2 < σ) : Summable fun v => ‖a v‖ * ((PlaceNorm₄ v : ℝ) ^ σ)⁻¹ :=
    ((summable_of_sum_le (fun _ => by positivity) (sum_below (σ := 2 * σ) (by linarith))).mul_left A).of_norm_bounded_eventually <| zero.mono fun v z => by
      have := (norm_nonneg _).trans (bound v)
      obtain ⟨p, _ | k, pr, -, e⟩ := exists_below v
      · rw [z (by simpa [e]), norm_zero, zero_mul, norm_zero]; positivity
      have := pr.pos
      grw [Real.norm_of_nonneg (by positivity), bound, e, pr.pow_minFac (by simp), Real.rpow_mul (by simp), Real.rpow_two, ← Nat.cast_pow]; gcongr <;> omega
  exact ⟨_, hol_of fun σ h => differentiableOn_tsum_of_summable_norm (sum h) (fun v => (differentiable_term _ v).differentiableOn)
    (isOpen_lt continuous_const continuous_re) fun v s m => term_le _ v m.out.le, fun s h => ((sum (by linarith)).of_norm_bounded fun v => term_le _ v le_rfl).hasSum⟩

theorem summable_terms (small : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1) (h : 1 < s.re) : Summable fun v => a v / (PlaceNorm₄ v : ℂ) ^ s :=
  (summable_norms h).of_norm_bounded_eventually (small.mono fun v l => by grw [norm_term, l, one_mul])

theorem exists_rest (small : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1) (bound : ∀ v, ‖a v‖ ≤ PlaceNorm₄ v) : ∃ H, Hol H ∧ ∀ s : ℂ, 1 < s.re →
    ∃ L, HasProd (fun v => (1 - a v / (PlaceNorm₄ v : ℂ) ^ s)⁻¹) L ∧ L * H s = exp (∑' v, a v / (PlaceNorm₄ v : ℂ) ^ s) := by
  have prod {σ : ℝ} (h : 1 / 2 < σ) := ((summable_norms (E := E) (σ := σ * 2) (by linarith)).mul_left 3).hasProdLocallyUniformlyOn_one_add
    (f := fun v (s : ℂ) => (1 - a v / (PlaceNorm₄ v : ℂ) ^ s) * exp (a v / (PlaceNorm₄ v : ℂ) ^ s) - 1) (isOpen_lt (continuous_const (y := σ)) continuous_re) (small.mono fun v l s m => by
      have le := (term_le (a v) v m.out.le).trans (mul_le_of_le_one_left (by positivity) l)
      have one := le.trans (inv_le_one_of_one_le₀ (Real.one_le_rpow (mod_cast (one_lt v).le) (by linarith)))
      generalize a v / _ = z at le one
      grw [show (1 - z) * exp z - 1 = (1 - z) * (exp z - 1 - z) - z ^ 2 by ring, norm_sub_le, norm_mul, norm_exp_sub_one_sub_id_le one,
        norm_sub_le_of_le norm_one.le one, Real.rpow_mul (by simp), Real.rpow_two, ← inv_pow, ← le, norm_pow]; linarith) fun v => by
      have := (differentiable_term (a v) v).continuous; fun_prop
  refine ⟨_, hol_of fun σ h => (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 (prod h)).differentiableOn (.of_forall fun S => .fun_finsetProd fun v _ =>
    ((((differentiable_term _ v).const_sub 1).mul (differentiable_term _ v).cexp).sub_const 1 |>.const_add 1).differentiableOn) (isOpen_lt continuous_const continuous_re), fun s h => ?_⟩
  have ne v : 1 - a v / (PlaceNorm₄ v : ℂ) ^ s ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    have : (1 : ℝ) < PlaceNorm₄ v := mod_cast one_lt v
    rw [norm_term, mul_inv_lt_iff₀ (by positivity), one_mul]; exact (bound v).trans_lt (Real.self_lt_rpow_of_one_lt this h))).ne_zero
  have sum := summable_terms small h
  have euler := (Complex.summable_log_one_add_of_summable sum.neg).hasSum.neg.cexp
  simp only [Function.comp_def, exp_neg, ← sub_eq_add_neg, exp_log (ne _)] at euler
  exact ⟨_, euler, (euler.mul ((prod one_half_lt_one).hasProd h)).unique (sum.hasSum.cexp.congr_fun fun v => by simp [ne v])⟩

theorem hasSum_half {ι : Type} {f : ι → ℝ} {x} (h : HasSum f x) (pos : ∀ i, 0 ≤ f i) : HasSum (fun i : ι × ℕ => f i.1 * (4 / 2 / 2 ^ i.2)) (x * 4) :=
  HasSum.mul (f := f) (g := fun k : ℕ => 4 / 2 / 2 ^ k) h (hasSum_geometric_two' 4) (h.summable.mul_of_nonneg (summable_geometric_two' 4) pos fun _ => by positivity)

theorem hasSum_log (bound : ∀ v, ‖a v‖ ≤ PlaceNorm₄ v) (h : 2 < s.re) : ∃ x, HasSum (fun i : Place E × ℕ => (a i.1 / (PlaceNorm₄ i.1 : ℂ) ^ s) ^ i.2 / i.2) x ∧
    HasProd (fun v => (1 - a v / (PlaceNorm₄ v : ℂ) ^ s)⁻¹) (exp x) ∧ ‖x‖ ≤ 4 * (finrank ℚ E * ∑' n : ℕ, ((n : ℝ) ^ (s.re - 1))⁻¹) := by
  have two (v : Place E) : (2 : ℝ) ≤ PlaceNorm₄ v := mod_cast one_lt v
  have le v : ‖a v / (PlaceNorm₄ v : ℂ) ^ s‖ ≤ ((PlaceNorm₄ v : ℝ) ^ (s.re - 1))⁻¹ := by grw [norm_term, bound, Real.rpow_sub_one (by linarith [two v]), inv_div]; rfl
  have half v := (le v).trans (inv_anti₀ two_pos ((two v).trans (Real.self_le_rpow_of_one_le (by linarith [two v]) (by linarith))))
  have norms := summable_norms (E := E) (σ := s.re - 1) (by linarith)
  have top := hasSum_half norms.hasSum fun _ => by positivity
  have dom (i : Place E × ℕ) : ‖(a i.1 / (PlaceNorm₄ i.1 : ℂ) ^ s) ^ i.2 / i.2‖ ≤ ((PlaceNorm₄ i.1 : ℝ) ^ (s.re - 1))⁻¹ * (4 / 2 / 2 ^ i.2) := by
    obtain ⟨v, _ | k⟩ := i
    · simp; positivity
    grw [norm_div, norm_pow, Complex.norm_natCast, div_le_self (by positivity) (by simp), pow_succ, mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (half v) k) (le v) (norm_nonneg _) (by simp)]
    exact le_of_eq (by rw [inv_pow]; field_simp; ring)
  obtain ⟨x, sum⟩ : Summable fun i : Place E × ℕ => (a i.1 / (PlaceNorm₄ i.1 : ℂ) ^ s) ^ i.2 / i.2 := top.summable.of_norm_bounded dom
  have lt v := (half v).trans_lt two_inv_lt_one
  have logs : HasSum (fun v => -log (1 - a v / (PlaceNorm₄ v : ℂ) ^ s)) x := sum.prod_fiberwise fun v => by simpa only using hasSum_taylorSeries_neg_log (lt v)
  refine ⟨x, sum, logs.cexp.congr_fun fun v => by
    simp [exp_neg, exp_log (isUnit_one_sub_of_norm_lt_one (lt v)).ne_zero], ?_⟩
  grw [sum.norm_le_of_bounded top dom, norms.tsum_le_of_sum_le (sum_norms (by linarith)), mul_comm]

theorem exists_series {J : Type} [Fintype J] {β : Place E → J → ℂ} (bound : ∀ v j, ‖β v j‖ ≤ PlaceNorm₄ v) (pos : ∀ v, ∀ k > 0, ∃ c ≥ (0 : ℝ), ∑ j, β v j ^ k = c) :
    ∃ a ≥ 0, ∀ s : ℂ, 2 < s.re → LSeriesSummable a s ∧ ∏' v, ∏ j, (1 - β v j / (PlaceNorm₄ v : ℂ) ^ s)⁻¹ = exp (LSeries a s) ∧
      ‖LSeries a s‖ ≤ Fintype.card J * (4 * (finrank ℚ E * ∑' n : ℕ, ((n : ℝ) ^ (s.re - 1))⁻¹)) := by
  let N (i : Place E × ℕ) := PlaceNorm₄ i.1 ^ i.2
  let a (m : ℕ) : ℂ := ∑' i : N ⁻¹' {m}, (∑ j, β i.1.1 j ^ i.1.2) / i.1.2
  refine ⟨a, fun m => tsum_nonneg fun ⟨⟨v, k⟩, _⟩ => ?_, fun s h => ?_⟩
  · obtain rfl | p := k.eq_zero_or_pos
    · simp
    obtain ⟨c, l, e⟩ := pos v k p
    simp only [e]; exact_mod_cast div_nonneg l k.cast_nonneg
  choose x sum prod le using fun j => hasSum_log (bound · j) h
  have : LSeriesHasSum a s (∑ j, x j) := ((hasSum_sum (s := univ) fun j _ => sum j).tsum_fiberwise N).congr_fun fun m => by
    rw [LSeries.term_of_ne_zero' (by rintro rfl; norm_num at h), ← tsum_div_const]
    refine tsum_congr fun ⟨i, (e : _ ^ _ = m)⟩ => ?_
    simp only [← e, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul, div_pow, ← sum_div]; ring
  rw [this.LSeries_eq, exp_sum]
  exact ⟨this.summable, (hasProd_prod fun j _ => prod j).tprod_eq, (norm_sum_le_of_le _ fun j _ => le j).trans (by simp)⟩

end FormsAsCovers.Summit.Tempered.Quarter
