import Mathlib

noncomputable section
namespace RankTwoForms.FewZeros
open Filter Topology Set Complex LSeries ComplexConjugate
open ArithmeticFunction hiding log
variable {b : ℕ → ℂ} {D : ℝ} {s : ℂ}

theorem summable_of_le_mangoldt (l : ∀ n, ‖b n‖ ≤ vonMangoldt n * D) (h : 1 < s.re) : LSeriesSummable b s :=
  ((LSeriesSummable_vonMangoldt h).smul D).norm.of_norm_bounded fun n => norm_term_le _ <| (l n).trans <| (le_abs_self _).trans (by simp [mul_comm])

theorem tendsto_mangoldt (u : ℝ) : Tendsto (fun ε : ℝ => ε * LSeries (vonMangoldt ·) (1 + ε + u * I)) (𝓝[>] 0) (𝓝 (if u = 0 then 1 else 0)) := by
  have z : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := continuous_ofReal.continuousWithinAt
  have a := (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1) (1 + 0 + u * I) (by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨(z.const_add 1).add_const (u * I), eventually_mem_nhdsWithin.mono fun ε p => by simpa using p.out.le⟩)
  have c : Tendsto (fun ε : ℝ => ε / (ε + u * I)) (𝓝[>] 0) (𝓝 (if u = 0 then 1 else 0)) := by
    split_ifs with e
    · exact tendsto_nhds_of_eventually_eq (eventually_mem_nhdsWithin.mono fun ε p => by simp [e, p.out.ne'])
    · simpa using! z.div (z.add_const (u * I)) (by simpa)
  refine .congr' (eventually_mem_nhdsWithin.mono fun ε p => ?_) (by simpa only [zero_mul, zero_add] using (z.mul a).add c)
  simp only [Function.comp_apply]
  rw [vonMangoldt.eqOn_LFunctionResidueClassAux isUnit_one (by simpa using p)]
  simp [vonMangoldt.residueClass, eq_iff_true_of_subsingleton]; ring_nf

theorem bessel (l : ∀ n, ‖b n‖ ≤ vonMangoldt n * D) {δ f : ℝ → ℝ} (i : f.Injective)
    (h : ∀ u, Tendsto (fun ε : ℝ => ε * LSeries b (1 + ε + f u * I)) (𝓝[>] 0) (𝓝 (δ u))) (F : Finset ℝ) : ∑ u ∈ F, δ u ^ 2 ≤ D ^ 2 := by
  have t := (continuous_re.tendsto _).comp <| (((tendsto_mangoldt 0).const_mul (D ^ 2 : ℂ)).add (tendsto_finsetSum F fun u _ =>
    tendsto_finsetSum F fun v _ => (tendsto_mangoldt (f u - f v)).const_mul (δ u * δ v : ℂ))).sub (tendsto_finsetSum F fun u _ => (h u).const_mul (2 * δ u : ℂ))
  refine sub_nonneg.1 ((ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => ?_)).trans_eq ?_); swap
  · simp [sub_eq_zero, i.eq_iff, sq, mul_assoc, ← Finset.mul_sum]; ring_nf
  have r (u : ℝ) : 1 < (1 + ε + u * I).re := by simpa
  have a u := (LSeriesSummable_vonMangoldt (r u)).hasSum.mul_left (ε : ℂ)
  refine (hasSum_re ((((a 0).mul_left _).add (hasSum_sum fun u _ => hasSum_sum fun v _ => (a _).mul_left _)).sub
    (hasSum_sum fun u _ => ((summable_of_le_mangoldt l (r _)).hasSum.mul_left _).mul_left _))).nonneg fun n => ?_
  obtain rfl | z := eq_or_ne n 0; simp
  let e (u : ℝ) := cexp (-(Real.log n * u * I))
  have k c (u : ℝ) : ε * term c (1 + ε + u * I) n = (ε * Real.exp (-(Real.log n * (1 + ε))) : ℝ) * c n * e u := by
    rw [term_of_ne_zero z, cpow_def_of_ne_zero (mod_cast z), mul_add, exp_add]; simp [e, exp_neg]; ring_nf
  have m u v : e (u - v) = e u * conj (e v) := by simp only [e, ← exp_conj, ← exp_add, map_neg, map_mul, conj_ofReal, conj_I, ofReal_sub]; ring_nf
  have o : e 0 = 1 := by simp [e]
  have w0 : 0 ≤ ε * Real.exp (-(Real.log n * (1 + ε))) := by positivity
  simp only [k, m, o]
  generalize ε * Real.exp _ = w at w0
  let P := ∑ u ∈ F, δ u * e (f u)
  have q : 0 ≤ (w * (vonMangoldt n * (D ^ 2 + P * conj P) - 2 * (b n * P))).re := by
    have := (re_le_norm _).trans (norm_mul_le_of_le (l n) (le_refl ‖P‖))
    rw [re_ofReal_mul, sub_re, re_ofReal_mul, mul_conj', two_mul, add_re (b n * P)]; norm_cast
    exact mul_nonneg w0 (by linarith [mul_nonneg (vonMangoldt_nonneg (n := n)) (sq_nonneg (D - ‖P‖))])
  refine q.trans_eq (congrArg _ ?_)
  simp only [P, map_sum]; rw [Finset.sum_mul_sum]
  simp only [mul_sub, mul_add, Finset.mul_sum, map_mul, conj_ofReal]
  congr 1; congr 1; ring
  exacts [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring]

theorem exists_squares (l : ∀ n, ‖b n‖ ≤ vonMangoldt n * D) (z : ∀ᶠ p in atTop, p.Prime → b p = 0) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R {s | 1 / 2 ≤ s.re} ∧ ∀ s, 1 < s.re → LSeries (fun n => b (n ^ 2)) (2 * s) = LSeries b s - R s := by
  let c := (range (· ^ 2))ᶜ.indicator b
  let g (x : ℕ × ℕ) := x.1 ^ (x.2 + 3)
  let w n := vonMangoldt n / (n : ℝ) ^ (2 / 5 : ℝ)
  have a : Summable (w ∘ g) := by
    refine ((LSeriesSummable_vonMangoldt (s := (2 / 5 * (3 : ℕ) : ℝ)) (by norm_num)).norm.mul_of_nonneg (summable_geometric_of_lt_one (r := (2 ^ (2 / 5 : ℝ))⁻¹)
      (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by simp)))) (fun _ => by positivity) fun _ => by positivity).of_nonneg_of_le
      (fun _ => div_nonneg vonMangoldt_nonneg (by positivity)) fun ⟨p, j⟩ => ?_
    obtain u | u := lt_or_ge p 2; · interval_cases p <;> simp [w, g]
    simp only [Function.comp_apply, w, g, norm_term_eq, ofReal_re, norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, ite_eq_right (by omega : p ≠ 0)]
    rw [vonMangoldt_apply_pow (by simp), Nat.cast_pow, ← Real.rpow_pow_comm (by simp), Real.rpow_mul_natCast (by simp), inv_pow, ← div_eq_mul_inv, div_div, add_comm, pow_add]
    have := vonMangoldt_nonneg (n := p); gcongr; exact mod_cast u
  have k : LSeriesSummable c (2 / 5 : ℝ) := by
    have := (summable_subtype_iff_indicator (f := w)).1 ((a.comp_injective (rangeSplitting_injective g)).congr fun x => congrArg w (apply_rangeSplitting g x))
    refine (this.mul_right D).abs.of_norm_bounded_eventually_nat (z.mono fun n z => ?_)
    by_cases e : c n = 0; · simp [term, e, mul_nonneg]
    obtain ⟨q, ne⟩ := indicator_apply_ne_zero.1 e
    obtain ⟨p, j, hp, pos, rfl⟩ := (isPrimePow_nat_iff n).1 (vonMangoldt_ne_zero_iff.1 fun e => ne (by simpa [e] using l n))
    obtain _ | _ | _ | j := j; omega; simp_all; exact (q ⟨p, rfl⟩).elim
    rw [indicator_of_mem (show _ ∈ range g from ⟨(p, j), rfl⟩), norm_term_eq, ite_eq_right (pow_ne_zero _ hp.ne_zero)]
    refine le_trans ?_ (le_abs_self _)
    simp only [c, w, indicator_of_mem q, ofReal_re, div_mul_eq_mul_div]; gcongr; exact l _
  refine ⟨LSeries c, fun s h => LSeries_analyticOnNhd c s (k.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe (lt_of_lt_of_le (by norm_num) h))), fun s h => ?_⟩
  refine ((((Nat.pow_left_injective two_ne_zero).hasSum_iff fun n m => ?_).2 ((summable_of_le_mangoldt l h).hasSum.sub
    (k.of_re_le_re (h.le.trans' (by norm_num))).hasSum)).congr_fun fun n => ?_).tsum_eq
  · simp only [term, c, indicator_of_mem (mem_compl m), sub_self]
  · simp [term, c, ← natCast_cpow_natCast_mul]

end RankTwoForms.FewZeros
