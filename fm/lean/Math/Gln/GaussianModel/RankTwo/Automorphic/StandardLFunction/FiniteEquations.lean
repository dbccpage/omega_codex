import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.DifferenceEquationFactor
import Gln.GaussianModel.RankTwo.Automorphic.Twists.Main

noncomputable section
namespace Automorphic.Standard
open Complex Set Filter Topology NumberField Twists
open scoped Real
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {b : Ideal (𝓞 F) → ℂ} {L : ℂ → ℂ}

theorem norm_div_le (z : ℂ) (n : ℕ) {σ : ℝ} {s : ℂ} (p : 0 < σ) (l : σ ≤ s.re) : ‖z / n ^ s‖ ≤ ‖z / n ^ (σ : ℂ)‖ := by
  rw [norm_div, norm_div, norm_natCast_cpow_of_re_ne_zero _ (p.trans_le l).ne', norm_natCast_cpow_of_re_ne_zero _ (mod_cast p.ne')]
  obtain rfl | n := n.eq_zero_or_pos
  · simp [p.ne', (p.trans_le l).ne']
  gcongr _ / ?_; exact Real.rpow_le_rpow_of_exponent_le (mod_cast n) l

theorem exists_far (h : Sums b L) (top : b ⊤ = 1) : ∃ σ, ∀ s : ℂ, σ ≤ s.re → 1 / 2 ≤ ‖L s‖ := by
  classical
  have two := (eventually_ge_atTop (2 : ℝ)).comap re
  have := tendsto_tsum_of_dominated_convergence (f := fun s 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s) (g := fun 𝔫 => if 𝔫 = ⊤ then 1 else 0) (h (2 : ℝ) (by simp)).summable.norm
    (fun 𝔫 => ?_) (two.mono fun s l _ => norm_div_le _ _ two_pos l)
  · obtain ⟨σ, e⟩ := eventually_atTop.1 (eventually_comap.1 (two.and (this.norm.eventually_const_le (u := 1 / 2) (by norm_num))))
    exact ⟨σ, fun s l => (h s (one_lt_two.trans_le (e _ l s rfl).1)).tsum_eq ▸ (e _ l s rfl).2⟩
  split_ifs with e
  · simp [e, top, tendsto_const_nhds]
  obtain z | l := lt_or_gt_of_ne (mt Ideal.absNorm_eq_one_iff.1 e)
  · exact tendsto_const_nhds.congr' (two.mono fun s l => by simp [Nat.lt_one_iff.1 z, ne_zero_of_re_pos (two_pos.trans_le l)])
  simp only [tendsto_zero_iff_norm_tendsto_zero (E := ℂ), norm_div, norm_natCast_cpow_of_pos l.pos]
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop_of_base_gt_one _ (mod_cast l)).comp tendsto_comap)

theorem smoothTwists (mom : Moment b 2) (top : b ⊤ = 1) {c₀ C : ℝ} (p : 0 < c₀) (h : ∀ᶠ 𝔮 in cofinite, ∀ B ψ, Admissible 𝔮 B ψ → ∃ (L c : _) (ρ : ι → ℂ),
    Sums (fun 𝔫 => b 𝔫 * ψ.χ 𝔫) L ∧ Shifts L c ρ ∧ ‖c‖ = c₀ * pnorm 𝔮 ^ 4 ∧ ∀ i, ‖ρ i‖ ≤ C + B) : SmoothTwists b := by
  obtain ⟨M, M₀, bound⟩ := exists_series_le mom
  obtain ⟨Q, bad⟩ := ((eventually_cofinite.1 h).image fun v => (pnorm v : ℝ)).bddAbove
  obtain ⟨m, card⟩ := exists_eq' (a' := Fintype.card ι)
  filter_upwards [eventually_ge_atTop 11, eventually_ge_atTop (m + 1)] with k big big'
  filter_upwards [reflects mom k (2 * m + 1), eventually_ne_atTop 0] with l refl l₀
  filter_upwards [refl, eventually_ge_atTop 18, eventually_ge_atTop M, eventually_ge_atTop C, eventually_ge_atTop c₀, eventually_gt_atTop Q,
    Real.tendsto_log_atTop.eventually_ge_atTop |c₀.log|, eventually_ge_atTop (10 * (m + 4) ^ 2 : ℝ)] with B refl large hM hC hc hQ hl hm T t 𝔮 q
  have one : 1 ≤ B := by linarith
  have B₀ := one_pos.trans_le one
  have T₁ := (one_le_pow₀ one).trans t.1
  have T₀ := one_pos.trans_le T₁
  have four : rexp (4 * Real.log (pnorm 𝔮)) = pnorm 𝔮 ^ 4 := (Real.exp_nat_mul _ 4).trans (by rw [Real.exp_log (pnorm_pos 𝔮)])
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = 2 * Real.log (pnorm 𝔮) + (c₀.log + m * T.log) / 2 := exists_eq
  refine refl T t 𝔮 q κ ?_ fun ψ adm => ?_
  · have := Real.log_nonneg one; have := Real.log_nonneg T₁
    have le : 1 + m * (k + 1) ≤ k ^ 2 := by nlinarith only [big']
    rify at le
    grw [eκ, add_sub_cancel_left, abs_div, abs_two, half_le_self (abs_nonneg _), abs_add_le, hl, abs_of_nonneg (by positivity), ← le,
      show T ≤ B ^ (k + 1) by grw [t.2, pow_succ']; gcongr; linarith]
    simp; linarith
  obtain ⟨L, c, ρ, sums, sh, e, near⟩ := not_not.1 (fun n => (bad ⟨𝔮, n, rfl⟩).not_gt (hQ.trans_le ((le_self_pow₀ one l₀).trans (mem_moduli.1 q).2.1))) B ψ adm
  obtain ⟨σ, far⟩ := exists_far sums (by rw [top, ← Ideal.one_eq_top, map_one, mul_one])
  obtain ⟨γ, fac, fe⟩ := sh.exists_factor (norm_pos_iff.1 (e ▸ mul_pos p (pow_pos (pnorm_pos 𝔮) _))) far
  replace bound := bound ψ L sums
  have le {s : ℂ} (i : s.re ∈ Icc (-1 / 2) (1 / 2)) : ‖γ s‖ ≤ rexp (2 * Real.log (pnorm 𝔮)) * B ^ (2 * m + 1) * (1 + |s.im|) ^ (2 * m + 1) := by
    grw [fac.le (u := Real.log (pnorm 𝔮)) (D := 3 * B) one (by linarith) (by grw [e, four, hc]) (fun i => by linarith [near i]) ⟨by linarith [i.1], i.2⟩, card, pow_succ' B, pow_mul]
    gcongr rexp ?_ * (_ * ?_ ^ _) * _ ^ ?_
    exacts [mul_le_of_le_one_right (by positivity) (by linarith [i.1]), by nlinarith only [large], by simp, by omega]
  have slow := (sh.tame (-1 / 2) (5 / 2)).slow (M := rexp (2 * Real.log (pnorm 𝔮)) * B ^ (2 * m + 1) * M) (k := 2 * m + 1) (by norm_num) (by positivity) fun s e => by
    obtain e | e := e
    · grw [fe s (by linarith), norm_mul, mirror, norm_conj, le (by norm_num [e]), bound _ (by norm_num [e])]; linarith
    grw [bound s (by linarith), ← one, ← abs_nonneg, ← Real.log_natCast_nonneg]; simp
  refine ⟨1, L, γ, _, by norm_num, sums, slow.mono (by norm_num) (by norm_num),
    ⟨fun s i => (fac.analytic i.2).differentiableWithinAt, _, by positivity, _, fun s i => le ⟨by linarith [i.1], i.2⟩⟩, fun s e => fe s (by linarith),
    fun s e => (le (by norm_num [e])).trans_eq (by rw [mul_pow, mul_one, mul_assoc]), fun s i => ?_, fac.turns, fun y h => ?_⟩
  · grw [bound s (by linarith [i.1]), ← abs_nonneg, ← Real.log_natCast_nonneg]; simpa
  have wide : 2 * B ^ 2 ≤ T * (2 / B ^ 9) := by grw [← t.1, ← pow_le_pow_right₀ one big]; field_simp; rfl
  have small : 5 * (m + 4) ^ 2 * (2 / B ^ 9) ≤ (B ^ 8)⁻¹ := by field_simp; linarith
  grw [← small, ← fac.steady (s := 1 / 2 + y * I) (κ := κ) card T₀ ?_ (by simp) ?_ (by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n := 8) one)]) fun i => ?_, ← abs_re_le_norm]
  · rw [← neg_add', abs_neg]; rfl
  · rw [eκ, mul_add, mul_div_cancel₀ _ two_ne_zero, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log p, Real.exp_log T₀, e, ← four]; ring_nf
  · grw [inv_le_iff_one_le_mul₀' T₀, ← wide, ← one]; norm_num
  grw [← wide, show 1 / 2 + y * I - ρ i - T * I = 1 / 2 + (y - T : ℝ) * I - ρ i by push_cast; ring, norm_sub_le, near, norm_add_le, norm_mul, norm_real, Real.norm_eq_abs, h]
  norm_num; nlinarith only [large, hC]

end Automorphic.Standard
