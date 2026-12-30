import Gln.Results.Clauses.LFunctions.Growth.VerticalStrips

set_option autoImplicit false

open Complex Filter Asymptotics
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Growth

theorem cpow_eq_exp {r : ℝ} (hr : 0 < r) (s : ℂ) : (r : ℂ) ^ s = exp ((Real.log r : ℝ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'), Complex.ofReal_log hr.le]

theorem prod_gammaR (μ : Multiset ℂ) (s : ℂ) : (μ.map fun x => Gammaℝ (s + x)).prod =
    exp (-((μ.card : ℂ) * (Real.log Real.pi : ℝ) / 2) * s) * exp (-((Real.log Real.pi : ℝ) * μ.sum / 2)) *
      (μ.map fun x => Gamma (((1 / 2 : ℝ) : ℂ) * s + x / 2)).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have e : ((1 / 2 : ℝ) : ℂ) * s + a / 2 = (s + a) / 2 := by push_cast; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.sum_cons, e,
      Gammaℝ_def, cpow_eq_exp Real.pi_pos, mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Nat.cast_succ]
    congr 2; ring

theorem member : St_member := by
  intro μ m C η Λ f a b d D hf hz h1 ha hb hd hL
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = exp (-((Real.log Real.pi : ℝ) * μ.sum / 2)) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ Complex.exp_ne_zero _
  have deg : 2 * ((μ.map fun x : ℂ => ((1 / 2 : ℝ), x / 2)).map Prod.fst).sum = μ.card := by
    rw [Multiset.map_map]
    simp only [Function.comp_def, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    ring
  refine ⟨{ a := a, m := m, entire := f, Q := Real.exp (Real.log C / 2 - μ.card * Real.log Real.pi / 2)
            gamma := μ.map fun x => (1 / 2, x / 2), ω := η * conj c / c, one := h1, series := fun s hs => ⟨(hL s hs).1, ?_⟩
            continuation := ⟨D.entire, ?_⟩, data := ⟨Real.exp_pos _, ?_, ?_⟩, equation := ?_, ramanujan := ha
            euler := ⟨b, 0, by norm_num, hb, ?_, fun s hs => ⟨(hL s hs).2.1, (hL s hs).2.2.1⟩⟩ },
    rfl, rfl, rfl, rfl, deg, ?_, ?_⟩
  · have n : s - 1 ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e, Complex.one_re] at hs
      exact lt_irrefl _ hs
    rw [(hL s hs).2.2.2, mul_div_cancel₀ _ (pow_ne_zero m n)]
  · obtain ⟨K, hK⟩ := hf 1 one_pos
    exact ⟨1 + 1, K, by norm_num, hK⟩
  · rw [norm_div, norm_mul, D.norm, one_mul, Complex.norm_conj, div_self (norm_ne_zero_iff.2 c0)]
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hg
    refine ⟨by norm_num, ?_⟩
    show 0 ≤ (x / 2).re
    rw [Complex.div_ofNat_re]
    linarith [D.re x hx]
  · intro Φ hΦ
    have ne : ∀ s : ℂ, s.re < 1 → s - 1 ≠ 0 := fun s hs e => by
      rw [sub_eq_zero.1 e, Complex.one_re] at hs
      exact lt_irrefl _ hs
    have key : ∀ s : ℂ, 0 < s.re → s.re < 1 → Λ s = Φ s * c * (s * (s - 1)) ^ m := fun s s0 s1 => by
      have q : ((Real.exp (Real.log C / 2 - μ.card * Real.log Real.pi / 2) : ℝ) : ℂ) ^ s =
          (C : ℂ) ^ (s / 2) * exp (-((μ.card : ℂ) * (Real.log Real.pi : ℝ) / 2) * s) := by
        rw [cpow_eq_exp (Real.exp_pos _), cpow_eq_exp D.pos, Real.log_exp, ← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
        ring
      have n := pow_ne_zero m (ne s s1)
      rw [D.eq s s0, hΦ s, q, prod_gammaR, ← hc, Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate, Complex.ofReal_zero,
        zero_mul, sub_zero, mul_pow]
      simp only [Function.comp_def]
      generalize (μ.map fun x => Gamma (((1 / 2 : ℝ) : ℂ) * s + x / 2)).prod = G
      generalize exp (-((μ.card : ℂ) * (Real.log Real.pi : ℝ) / 2) * s) = E
      generalize (C : ℂ) ^ (s / 2) = B
      generalize (s - 1) ^ m = P at n ⊢
      field_simp
    intro s s0 s1
    have z : s ≠ 0 := fun e => by
      rw [e, Complex.zero_re] at s0
      exact lt_irrefl _ s0
    have r : (1 - conj s).re = 1 - s.re := by rw [Complex.sub_re, Complex.conj_re, Complex.one_re]
    have e := D.equation s
    have u : conj ((1 - conj s) * (1 - conj s - 1)) = s * (s - 1) := by
      simp only [map_mul, map_sub, map_one, Complex.conj_conj]; ring
    rw [key s s0 s1, key (1 - conj s) (by linarith) (by linarith), map_mul, map_mul, map_pow, u, ← mul_assoc] at e
    have e' := mul_right_cancel₀ (pow_ne_zero m (mul_ne_zero z (ne s s1))) e
    rw [eq_div_of_mul_eq c0 e']
    ring
  · exact IsBigO.of_bound d (Eventually.of_forall fun n => by simpa using hd n)
  · show (2 * Real.pi) ^ (2 * ((μ.map fun x : ℂ => ((1 / 2 : ℝ), x / 2)).map Prod.fst).sum) *
      Real.exp (Real.log C / 2 - μ.card * Real.log Real.pi / 2) ^ 2 *
      ((μ.map fun x : ℂ => ((1 / 2 : ℝ), x / 2)).map fun g => g.1 ^ (2 * g.1)).prod = C
    have e : Real.exp (Real.log C / 2 - μ.card * Real.log Real.pi / 2) ^ 2 = C / Real.pi ^ μ.card := by
      rw [sq, ← Real.exp_add, show Real.log C / 2 - μ.card * Real.log Real.pi / 2 + (Real.log C / 2 - μ.card * Real.log Real.pi / 2) =
        Real.log C - μ.card * Real.log Real.pi by ring, Real.exp_sub, Real.exp_nat_mul, Real.exp_log D.pos, Real.exp_log Real.pi_pos]
    have e2 : (1 / 2 : ℝ) ^ (2 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [deg, e, Multiset.map_map, Real.rpow_natCast]
    simp only [Function.comp_def, e2, Multiset.map_const', Multiset.prod_replicate]
    have := Real.pi_pos
    rw [mul_pow, one_div, inv_pow]
    field_simp
  · intro s hs
    have hs' : f s = 0 := hs
    have e := D.product s
    rw [hs', zero_mul, zero_mul] at e
    refine (mul_eq_zero.1 e).imp (hz s) fun h => ?_
    obtain ⟨x, hx, h⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 (inv_eq_zero.1 h)
    refine ⟨(1 / 2, x / 2), Multiset.mem_map_of_mem _ hx, n, ?_⟩
    show ((1 / 2 : ℝ) : ℂ) * s + x / 2 = -n
    push_cast
    linear_combination hn / 2

end MainClauses.ArithmeticGeometry.Growth
