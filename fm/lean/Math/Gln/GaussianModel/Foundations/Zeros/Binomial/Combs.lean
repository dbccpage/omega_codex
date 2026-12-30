import Gln.GaussianModel.Foundations.Zeros.Binomial.LipschitzProfileEnergy

noncomputable section
namespace GaussianFoundations.Zeros.Binom
open MeasureTheory Filter Topology Set Real
open scoped ContDiff
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {A χ : ℝ → ℝ} {r M : ℝ}

structure IsComb (𝓔 : Energy Z) (A Ψ : ℝ → ℝ) (r M : ℝ) : Prop where
  tame : 𝓔.Tame (plain Z Ψ)
  mass : mass (plain Z Ψ) ≤ M
  comass : comass (plain Z Ψ) ≤ M
  le : A ≤ Ψ
  near : ∀ ξ ≥ -1 / 2, Ψ ξ = A ξ
  tooth (n : ℕ) {ξ} : r ≤ exp ξ → A (ξ + log (n + 1)) ≤ Ψ ξ

theorem integral_window {f : ℝ → ℝ} (z : ∀ v, r ≤ |v| → f v = 0) : ∫ v in -r..r, f v = ∫ v, f v :=
  intervalIntegral.integral_eq_integral_of_support_subset fun v h => Ioo_subset_Ioc_self (abs_lt.1 (lt_of_not_ge (mt (z v) h)))

theorem compact_window {f : ℝ → ℝ} (z : ∀ v, r ≤ |v| → f v = 0) : HasCompactSupport f :=
  .intro (isCompact_closedBall 0 r) fun v h => z v (le_of_lt (by simpa using h))

theorem exists_comb [Riemann] (gives : S.Gives 𝓔) {g k : ℝ → ℝ} {V δ ε : ℝ} (d : ∀ v, HasDerivAt A (exp v * g v) v)
    (d' : ∀ v, HasDerivAt g (k v) v) (c : Continuous k) (n : 0 ≤ A) (z : ∀ v, r ≤ |v| → A v = 0) (hV : ∫ v in -r..r, |k v| ≤ V)
    (hν : ∫ v in -r..r, exp v * A v = 8 * V * δ ^ 2) (p : 0 < δ) (l : δ ≤ r) (small : r ≤ 1 / 10) (hε : 0 < ε) :
    ∃ Ψ, IsComb 𝓔 A Ψ r (162 * (V * δ)) ∧ 𝓔.E (plain Z Ψ) ≤ ε := by
  have hr := p.le.trans l
  have V₀ : 0 ≤ V := (intervalIntegral.integral_nonneg (neg_le_self hr) fun _ _ => abs_nonneg _).trans hV
  have cA : Continuous A := continuous_iff_continuousAt.2 fun v => (d v).continuousAt
  have z₁ {v} (h : r ≤ v) := z v (h.trans (le_abs_self v))
  have two := log_two_gt_d9
  obtain ⟨R, lR, hR⟩ := hasLogShiftSum_smooth d d' c n hr z
  obtain ⟨P, lP, hP⟩ := hasLogShiftSum_parabola p
  let φ (ξ : ℝ) := exp ξ * max (δ - exp ξ) 0
  let Φ (ξ : ℝ) := R ξ + 48 * V / δ * P ξ
  have lip : Lip Φ := lR.add (lP.mul _)
  have teeth (ξ) : HasLogShiftSum (fun ξ => A ξ - 48 * V / δ * φ ξ) ξ (Φ ξ) := by
    convert (hR ξ).2.sub ((hP ξ).1.mul_left (48 * V / δ)) using 1
    simp only [Φ, hν]; field_simp; ring
  have far {ξ} (h : δ ≤ exp ξ) : HasLogShiftSum A ξ (Φ ξ) := (teeth ξ).congr_fun fun n => by
    simp [φ, h.trans (exp_le_exp.2 (le_add_of_nonneg_right (log_nonneg (x := n + 1) (by simp))))]
  have near (ξ) (h : ξ ≥ -1 / 2) : Φ ξ = A ξ := by
    refine ((far (by linarith [add_one_le_exp ξ])).unique (hasSum_single 0 fun n h => z₁ ?_)).trans (by simp)
    linarith [log_le_log two_pos (show (2 : ℝ) ≤ n + 1 by norm_cast; omega)]
  have pos (ξ) : 0 ≤ Φ ξ := by
    rcases le_total δ (exp ξ) with h | h
    · exact (far h).nonneg fun _ => n _
    · simp only [Φ]; grw [← neg_le_of_abs_le (hR ξ).1, hV, ← (hP ξ).2.2 h]; field_simp; simp
  have upper (ξ) : Φ ξ ≤ 9 * V * exp ξ := by
    simp only [Φ]; grw [le_of_abs_le (hR ξ).1, hV, (hP ξ).2.1]; field_simp; linarith
  have left : Left Φ := ⟨lip.continuous, ⟨9 * V * exp r, fun ξ => by
    rcases le_total ξ r with h | h
    · grw [abs_of_nonneg (pos ξ), upper, h]
    · rw [near ξ (by linarith), z₁ h, abs_zero]; positivity⟩, fun ξ h => by rw [near ξ (by linarith), z₁ (by linarith)]⟩
  have left' : Left fun ξ => A ξ - 48 * V / δ * φ ξ := by
    obtain ⟨a, b⟩ := (compact_window z).exists_bound_of_continuous cA
    refine ⟨by fun_prop, ⟨a + 48 * V / δ * δ ^ 2, fun ξ => norm_sub_le_of_le (b ξ) ?_⟩, fun ξ h => ?_⟩
    · rw [norm_of_nonneg (by positivity)]; gcongr
      simp only [φ, mul_max_of_nonneg _ _ (exp_pos ξ).le]
      exact max_le (by nlinarith [sq_nonneg (δ - exp ξ), exp_pos ξ]) (by rw [mul_zero]; positivity)
    · simp [φ, z₁ (show r ≤ ξ by linarith), show δ ≤ exp ξ by linarith [add_one_le_exp ξ]]
  obtain ⟨Ψ, tame, energy, nonneg, le, eq⟩ := left.truncate gives lip pos (fun _ => left'.tilde_hasLogShiftSum left teeth) (log δ) hε
  simp only [ge_iff_le, log_le_iff_le_exp p] at eq
  replace near (ξ) (h : ξ ≥ -1 / 2) : Ψ ξ = A ξ := by rw [eq ξ (by linarith [add_one_le_exp ξ]), near ξ h]
  have iA : Integrable A := cA.integrable_of_hasCompactSupport (compact_window z)
  have mA : ∫ v, A v ≤ 2 * (8 * V * δ ^ 2) := by
    rw [← hν, ← integral_window z, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (neg_le_self hr) iA.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) ..) fun v m => ?_
    rw [← mul_assoc]; exact le_mul_of_one_le_left (n v) (by linarith [add_one_le_exp v, m.1])
  have m : mass (plain Z Ψ) ≤ 81 * (V * δ) := by
    have i := ((integrableOn_exp_Iic (log δ)).integrable_indicator measurableSet_Iic).const_mul (9 * V)
    have j (n : ℕ) (_ : n ∈ Finset.range ⌊2 / δ⌋₊) := iA.comp_add_right (log (n + 1))
    rw [mass_plain]
    refine (integral_mono_of_nonneg (.of_forall nonneg) (i.add (integrable_finsetSum _ j)) (.of_forall fun ξ => (le ξ).trans ?_)).trans ?_
    · by_cases h : ξ ≤ log δ
      · exact le_add_of_le_of_nonneg (by simpa [h] using upper ξ) (Finset.sum_nonneg fun _ _ => n _)
      refine le_add_of_nonneg_of_le (by simp [h]) ?_
      replace h := (log_le_iff_le_exp p).1 (le_of_not_ge h)
      refine ((far h).unique (hasSum_sum_of_ne_finset_zero fun n m => z₁ (le_trans (b := log 2) (by linarith) ?_))).le
      have : 2 / δ < (n + 1 : ℕ) := Nat.lt_of_floor_lt (by simpa [Nat.lt_succ_iff] using m)
      rw [log_le_iff_le_exp two_pos, exp_add, exp_log (by positivity)]
      grw [← h]; exact_mod_cast ((div_lt_iff₀' p).1 this).le
    · rw [integral_add' i (integrable_finsetSum _ j), integral_finsetSum _ j, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_exp_Iic, exp_log p]
      simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      grw [mA, Nat.floor_le (by positivity)]; field_simp; linarith
  refine ⟨Ψ, ⟨tame, by linarith [mul_nonneg V₀ p.le], le_trans (b := 2 * mass (plain Z Ψ)) ?_ (by linarith), fun ξ => ?_, near, fun j ξ h => ?_⟩, energy⟩
  · rw [mass, ← integral_const_mul]
    refine integral_mono (𝓔.profile tame.1).isBdd.integrable_exp ((𝓔.profile tame.1).isBdd.integrable.const_mul _) fun σ => ?_
    rcases le_total (Z.pos σ) r with h | h
    · exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le two_pos).1 (by linarith)) (nonneg _)
    · simp [plain, near (Z.pos σ) (by linarith), z₁ h]
  · rcases le_total (-1 / 2) ξ with h | h
    · exact (near ξ h).ge
    · exact (z ξ (le_abs.2 (.inr (by linarith)))).trans_le (nonneg ξ)
  · rw [eq ξ (l.trans h)]; exact le_hasSum (far (l.trans h)) j fun _ _ => n _

structure Shape (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : 0 ≤ χ
  pos : 0 < χ 0
  zero (y) : 1 ≤ |y| → χ y = 0

theorem Shape.zero_div (h : Shape χ) (p : 0 < r) (v) (l : r ≤ |v|) : χ (v / r) = 0 := h.zero _ (by rwa [abs_div, abs_of_pos p, one_le_div p])

theorem Shape.combs [Riemann] (h : Shape χ) (gives : S.Gives 𝓔) (j : ℝ) :
    ∃ M > 0, ∀ᶠ r in 𝓝[>] 0, ∀ ε > 0, ∃ Ψ, IsComb 𝓔 (fun ξ => exp (j * ξ) * χ (ξ / r)) Ψ r M ∧ 𝓔.E (plain Z Ψ) ≤ ε := by
  obtain ⟨d₁, s₁⟩ := contDiff_infty_iff_deriv.1 h.smooth
  obtain ⟨d₂, s₂⟩ := contDiff_infty_iff_deriv.1 s₁
  have := d₁.continuous; have := d₂.continuous; have := s₂.continuous
  let k (r y : ℝ) := exp ((j - 1) * (r * y)) * (r ^ 2 * j * (j - 1) * χ y + r * (2 * j - 1) * deriv χ y + deriv (deriv χ) y)
  obtain ⟨M, hM, b⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
    (f := fun p => (k p.1 p.2, exp (p.1 * p.2) * (exp (j * (p.1 * p.2)) * χ p.2))) (by fun_prop)).isBounded.exists_pos_norm_le
  refine ⟨324 * M, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (b := (0 : ℝ)) (a := 1 / 10) (by norm_num)] with r ⟨p, small⟩ ε hε
  replace b (v) (m : v ∈ Icc (-r) r) := norm_prod_le_iff.1 (b _ (mem_image_of_mem _ (x := (r, v / r))
    ⟨⟨p.le, by linarith⟩, by simpa [le_div_iff₀ p, div_le_iff₀ p] using m⟩))
  have bound {f : ℝ → ℝ} {c} (h : ∀ v ∈ Icc (-r) r, ‖f v‖ ≤ c) : ∫ v in -r..r, f v ≤ c * (2 * r) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const fun v m => h v (Ioc_subset_Icc_self (uIoc_of_le (neg_le_self p.le) ▸ m))
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at this
    exact le_of_abs_le this
  obtain ⟨ν, e⟩ : ∃ ν, ∫ v in -r..r, exp v * (exp (j * v) * χ (v / r)) = ν := ⟨_, rfl⟩
  have n (y) : 0 ≤ χ y := h.nonneg y
  have ν₀ : 0 < ν := e ▸ intervalIntegral.integral_pos (neg_lt_self p) (by fun_prop) (fun v _ => by have := n (v / r); positivity)
    ⟨0, by simp [p.le, h.pos]⟩
  have ν₁ : ν ≤ M * (2 * r) := e ▸ bound fun v m => by simpa only [mul_div_cancel₀ _ p.ne'] using (b v m).2
  have l : √(ν * r / (16 * M)) ≤ r := by grw [sqrt_le_left p.le, ν₁]; field_simp; norm_num
  have D {f : ℝ → ℝ} (d : Differentiable ℝ f) (v) : HasDerivAt (fun v => f (v / r)) (deriv f (v / r) * (1 / r)) v :=
    (d _).hasDerivAt.comp v ((hasDerivAt_id v).div_const r)
  have E (j v : ℝ) := ((hasDerivAt_id' v).const_mul j).exp
  obtain ⟨Ψ, c, e⟩ := exists_comb gives (A := fun ξ => exp (j * ξ) * χ (ξ / r)) (V := 2 * M / r) (k := fun v => k r (v / r) / r ^ 2)
    (g := fun v => exp ((j - 1) * v) * (j * χ (v / r) + deriv χ (v / r) / r))
    (fun v => ((E j v).mul (D d₁ v)).congr_deriv (by rw [sub_one_mul, exp_sub]; field_simp))
    (fun v => ((E (j - 1) v).mul (((D d₁ v).const_mul j).fun_add ((D d₂ v).div_const r))).congr_deriv (by
      simp only [k, mul_div_cancel₀ _ p.ne']; field_simp; ring)) (by fun_prop) (fun v => mul_nonneg (exp_pos _).le (n _))
    (fun v l => by simp [h.zero_div p v l])
    ((bound (c := M / r ^ 2) fun v m => by rw [norm_abs_eq_norm, norm_div, norm_of_nonneg (sq_nonneg r)]; gcongr; exact (b v m).1).trans_eq (by field_simp))
    (by rw [e, sq_sqrt (by positivity)]; field_simp; norm_num) (by positivity) l small hε
  have : 162 * (2 * M / r * √(ν * r / (16 * M))) ≤ 324 * M := by grw [l]; field_simp; norm_num
  exact ⟨Ψ, { c with mass := c.mass.trans this, comass := c.comass.trans this }, e⟩

end GaussianFoundations.Zeros.Binom
