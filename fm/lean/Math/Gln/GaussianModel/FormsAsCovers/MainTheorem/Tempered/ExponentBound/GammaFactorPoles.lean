import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.LandauVanishingOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.EulerProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.PolynomialFrame

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex Filter Metric Finset
open Infinity.Polar (pol)
open scoped Classical

theorem norm_gamma_le {z : ℂ} (h : 0 < z.re) : ‖Gammaℂ z‖ ≤ 2 * Real.Gamma z.re := by
  have : ‖(2 * Real.pi : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simpa using h.le)
  grw [Gammaℂ_def, norm_mul, norm_mul, this, Gamma_eq_integral h, GammaIntegral, MeasureTheory.norm_integral_le_integral_norm, Real.Gamma_eq_integral h]
  exact (congrArg₂ _ (by simp) (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x p => by simp [norm_cpow_eq_rpow_re_of_pos p, norm_exp])).le

theorem gamma_ne {z : ℂ} (h : 0 < z.re) : Gammaℂ z ≠ 0 := by simp [Gammaℂ_def, Gamma_ne_zero_of_re_pos h]

theorem exists_gamma (C : ℝ) : ∃ B ≥ 1, (∀ z : ℂ, z.re ∈ Set.Icc 1 C → ‖Gammaℂ z‖ ≤ B) ∧ ∀ z, ‖z‖ ≤ C → ‖(Gammaℂ z)⁻¹‖ ≤ B ∧ ‖(Gammaℂ z)⁻¹‖ ≤ B * ‖z‖ := by
  obtain ⟨a, x⟩ := (isCompact_Icc (a := 1) (b := C)).bddAbove_image (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun _ m => one_pos.trans_le m.1)
  obtain ⟨b, y⟩ := (isCompact_closedBall 0 C).exists_bound_of_continuousOn differentiable_Gammaℂ_inv.continuous.continuousOn
  obtain ⟨c, z⟩ := (differentiable_Gammaℂ_inv.contDiff (n := 1)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 C)
  obtain ⟨B, one, l₁, l₂, l₃⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (2 * a)).and ((eventually_ge_atTop b).and (eventually_ge_atTop (c : ℝ))))).exists
  refine ⟨B, one, fun s m => by grw [norm_gamma_le (one_pos.trans_le m.1), x ⟨_, m, rfl⟩, l₁], fun s l => ⟨(y s (by simpa)).trans l₂, ?_⟩⟩
  grw [← l₃]; simpa [Gammaℂ_def 0] using z.norm_sub_le (mem_closedBall_zero_iff.2 l) (mem_closedBall_self ((norm_nonneg _).trans l))

variable {E : Type} [Field E] [NumberField E] {A : Invariants} {f g : Cusp E} {q : ℕ} {t : ℝ} {Λ : ℂ → ℂ} {s : ℂ}

variable (A f g q Λ) in
def bare (s : ℂ) : ℂ := Λ s / ((q * (discr E).natAbs ^ (f.n * g.n) : ℕ) : ℂ) ^ (s / 2) * ∏ x, (Gammaℂ (s + A.shift f g x))⁻¹

theorem bare_eq_zero (x) : bare A f g q Λ (-A.shift f g x) = 0 := mul_eq_zero_of_right _ (prod_eq_zero (mem_univ x) (by simp [Gammaℂ_def]))

theorem shift_low (H : A.ExponentBoundHypotheses) (x) : -1 < (A.shift f g x).re := by
  have a := abs_lt.1 (H.generic f x.1.embedding x.2.1); have b := abs_lt.1 (H.generic g x.1.embedding x.2.2)
  simp only [Invariants.shift, div_ofNat_re, add_re, conj_re, intCast_re, Int.cast_abs]
  grw [← abs_nonneg]; linarith

section
variable {β : GaussianFoundations.Ideles.Place E → Fin f.n × Fin g.n → ℂ} (R : A.IsRankin f g β q t Λ)
include R

theorem level_pos : 0 < q * (discr E).natAbs ^ (f.n * g.n) := by have := R.conductor.1; have := discr_ne_zero E; positivity

theorem bare_entire : Differentiable ℂ (bare A f g q Λ) :=
  have ne := (Nat.cast_ne_zero (R := ℂ)).2 (level_pos R).ne'
  (R.entire.div ((differentiable_id.div_const _).const_cpow (.inl ne)) fun _ => cpow_ne_zero_iff.2 (.inl ne)).mul
    (.fun_finsetProd fun _ _ => differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _))

theorem bare_eq (H : A.ExponentBoundHypotheses) (h : 1 < s.re) : bare A f g q Λ s = (s - t * I) * (s - t * I - 1) * ∏' v, ∏ x, (1 - β v x / (PlaceNorm₄ v : ℂ) ^ s)⁻¹ := by
  have := (cpow_ne_zero_iff (y := s / 2)).2 (.inl (Nat.cast_ne_zero.2 (level_pos R).ne'))
  have : ∏ x, Gammaℂ (s + A.shift f g x) ≠ 0 := prod_ne_zero_iff.2 fun x _ => gamma_ne (by rw [add_re]; linarith [shift_low H x])
  rw [bare, R.eq s h, prod_inv_distrib]; field_simp

end

theorem exists_convex (H : A.ExponentBoundHypotheses) (C : ℕ) : ∃ a : ℕ, ∀ {E : Type} [Field E] [NumberField E] {g : Cusp E} {β q t Λ}, A.IsRankin g g β q t Λ → ∀ Q ≥ 2,
    (discr E).natAbs ≤ Q ^ finrank ℚ E → g.n ≤ C → A.cond g ≤ C ^ finrank ℚ E → (∀ x, ‖A.shift g g x‖ ≤ C) → ∀ s ∈ ball 3 (5 / 2),
      ‖bare A g g q Λ s‖ ≤ ‖s - 1 / 2‖ ^ #{x | A.shift g g x = -(1 / 2)} * (Q ^ a) ^ finrank ℚ E := by
  obtain ⟨B, one, up, down⟩ := exists_gamma (7 + C)
  obtain ⟨ζ, pζ, eζ⟩ : ∃ ζ ≥ 0, ∑' n : ℕ, ((n : ℝ) ^ (7 - 1 : ℝ))⁻¹ = ζ := ⟨_, by positivity, rfl⟩
  refine (pol fun Q => ((C ^ C * C ^ C : ℕ) * Q ^ (C * C)) ^ 4 * B ^ (C * C) * Real.exp (C * C * (4 * ζ)) * 26 ^ 2 * B ^ (C * C)).imp
    fun a power E _ _ g β q t Λ R Q two disc rank cond size s m => ?_
  obtain rfl := (R.nonzero rfl).1
  have pC := g.pos.trans_le rank; have level := level_pos R
  have count : Fintype.card (InfinitePlace E × Fin g.n × Fin g.n) ≤ C * C * finrank ℚ E := by
    grw [Fintype.card_prod, Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨_, InfinitePlace.mk_embedding w⟩, Embeddings.card, Fintype.card_prod, Fintype.card_fin, rank, mul_comm]
  have top : q * (discr E).natAbs ^ (g.n * g.n) ≤ (C ^ C * C ^ C * Q ^ (C * C)) ^ finrank ℚ E := by
    grw [R.conductor.2, cond, disc]; simp only [mul_pow, pow_right_comm _ (finrank ℚ E)]; gcongr <;> omega
  have near := abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 m))
  have short : ‖s‖ ≤ 6 := (norm_lt_of_mem_ball m).le.trans (by norm_num)
  rw [sub_re, re_ofNat] at near
  have strip := convexity (M := (((C ^ C * C ^ C : ℕ) * Q ^ (C * C)) ^ 4 * B ^ (C * C) * Real.exp (C * C * (4 * ζ))) ^ finrank ℚ E) (s := s) R.entire R.order R.equation
    (by positivity) (fun s e => by
      obtain ⟨-, prod, le⟩ := (exists_series R.bound (R.positive rfl)).choose_spec.2 s (by linarith)
      have gamma : ‖∏ x, Gammaℂ (s + A.shift g g x)‖ ≤ (B ^ (C * C)) ^ finrank ℚ E := by
        grw [norm_prod, prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => up (s + A.shift g g x) (by rw [add_re]; constructor <;> linarith [shift_low H x, (re_le_norm _).trans (size x)]),
          prod_const, card_univ, pow_le_pow_right₀ one count, pow_mul]
      rw [e, eζ] at le
      rw [R.eq s (by linarith), prod]
      simp only [norm_mul, ofReal_zero, zero_mul, sub_zero, mul_pow _ _ (finrank ℚ E), mul_assoc]
      gcongr _ * (_ * (?_ * (?_ * ?_)))
      · grw [norm_natCast_cpow_of_pos level, Real.rpow_le_rpow_of_exponent_le (z := (4 : ℕ)) (mod_cast level) (by norm_num [e]), Real.rpow_natCast, top, pow_right_comm]; simp
      grw [norm_exp_le_exp_norm, le, ← Real.exp_nat_mul, Fintype.card_prod, Fintype.card_fin, rank]; exact le_of_eq (congrArg _ (by push_cast; ring))) (by linarith) (by linarith)
  have gamma x : ‖(Gammaℂ (s + A.shift g g x))⁻¹‖ ≤ B * if A.shift g g x = -(1 / 2) then ‖s - 1 / 2‖ else 1 := by
    have := down _ (norm_add_le_of_le (short.trans (by norm_num)) (size x))
    split_ifs with e; exacts [this.2.trans_eq (by rw [e, sub_eq_add_neg]), this.1.trans_eq (mul_one _).symm]
  have base : 1 ≤ ‖((q * (discr E).natAbs ^ (g.n * g.n) : ℕ) : ℂ) ^ (s / 2)‖ := by
    rw [norm_natCast_cpow_of_pos level]; exact Real.one_le_rpow (mod_cast level) (by rw [div_ofNat_re]; linarith)
  have square : ‖s + 20‖ ^ 2 ≤ (26 ^ 2) ^ finrank ℚ E := le_trans (by grw [norm_add_le, short]; norm_num) (le_self_pow₀ (by norm_num) finrank_pos.ne')
  grw [bare, norm_mul, norm_div, ← base, strip, square, norm_prod, prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => gamma x, prod_mul_distrib, ← prod_filter, prod_const, prod_const,
    card_univ, pow_le_pow_right₀ one count, pow_mul B (C * C), ← power Q (mod_cast two)]
  simp only [mul_pow _ _ (finrank ℚ E), div_one]; exact le_of_eq ((mul_assoc ..).symm.trans (mul_comm ..))

theorem exists_degree (H : A.ExponentBoundHypotheses) (C : ℕ) : ∃ a : ℕ, ∀ {E : Type} [Field E] [NumberField E] {g : Cusp E} {β q t Λ}, A.IsRankin g g β q t Λ → ∀ Q ≥ 2,
    (discr E).natAbs ≤ Q ^ finrank ℚ E → g.n ≤ C → A.cond g ≤ C ^ finrank ℚ E → (∀ x, ‖A.shift g g x‖ ≤ C) →
      (∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → bare A g g q Λ s ≠ 0) → finrank ℚ E ≤ C * #{x | A.shift g g x = -(1 / 2)} → finrank ℚ E < 2 ^ Q ^ a := by
  obtain ⟨a, convex⟩ := exists_convex H C
  refine (pol fun Q => (C * 4 : ℕ) + 2 * (57600 * (Q ^ (a * C)) ^ 4)).imp fun b power E _ _ g β q t Λ R Q two disc rank cond size riemann many => ?_
  obtain ⟨rfl, right⟩ := R.nonzero rfl
  obtain ⟨c, pos, series⟩ := exists_series R.bound (R.positive rfl)
  have := order_le (Q := Q ^ (a * C)) (d := #{x | A.shift g g x = -(1 / 2)}) (Nat.one_le_pow _ _ (by omega)) (bare_entire R) (fun s h => (lt_or_ge s.re 1).elim (riemann s h) fun l =>
      mul_ne_zero (div_ne_zero (right s l) (cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 (level_pos R).ne'))))
        (prod_ne_zero_iff.2 fun x _ => inv_ne_zero (gamma_ne (by rw [add_re]; linarith [shift_low H x])))) pos
    (fun s h => ⟨(series s h).1, by rw [bare_eq R H (by linarith), (series s h).2.1]; simp⟩) fun s m => (convex R Q two disc rank cond size s m).trans (by
      rw [mul_pow, Nat.cast_pow, pow_mul _ a, ← pow_mul _ C]; gcongr; exact one_le_pow₀ (mod_cast one_le_two.trans two))
  replace power : C * 4 + 2 * (57600 * (Q ^ (a * C)) ^ 4) ≤ Q ^ b := mod_cast power Q (mod_cast two)
  generalize 57600 * (Q ^ (a * C)) ^ 4 = T at this power
  grw [many, this, ← Nat.pow_le_pow_right two_pos power, pow_add, pow_mul 2 2, ← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by simp) _) (by simp)

end FormsAsCovers.Summit.Tempered.Quarter
