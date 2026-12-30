import Gln.ZilberPink.SiegelEffective.ScaleArithmetic

set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPink
namespace LeR
variable {j R b : ℕ} {x y : ℝ}
theorem at' (h : x ≤ R) (h0 : 0 ≤ x) : LeR j R x := atom h0 h
theorem div (hx : LeR j R x) (hy : LeR j R y⁻¹) : LeR (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem sub (hx : LeR j R x) (hy : LeR j R y) : LeR (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.of_le (abs_neg y).le)
theorem inv_mul (hx : LeR j R x⁻¹) (hy : LeR j R y⁻¹) : LeR (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem inv_pow (hx : LeR j R x⁻¹) (hb : Le j R b) : LeR (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem inv_div (hy : LeR j R y) (hx : LeR j R x⁻¹) : LeR (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.div hx
theorem sqrt (h : x ≤ R) : LeR j R (Real.sqrt x) := atom (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem log (hx : LeR j R x) (hy : LeR j R x⁻¹) : LeR (j + 1) R (Real.log x) := by
  refine (hx.abs.add hy.abs).of_le (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end LeR
variable {g M R n : ℕ} {x y : ℝ}
theorem stepR0 (hR : Big R) (h : LeR 99 R x) : x ≤ E 1 R := le_E_succ_of_realScaleLe (k := 0) hR h
theorem mul_le_E_succ_of_realScaleLe {k : ℕ} (hR : Big R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : LeR 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (le_E_succ_of_realScaleLe hR ((LeR.cast (Le.atom le_rfl)).mul h))
theorem inv_min_le (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem Big.inv_one (hR : Big R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem lt_two (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem sq1 {ι : Type} [Fintype ι] (hR : Big R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  step0 hR (by rw [Fintype.card_prod]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
theorem io1 (hR : Big R) (h : g ≤ R) : Fintype.card (SymplecticIndex g) ≤ E 1 R :=
  step0 hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
theorem io2 (hR : Big R) (h : g ≤ R) : Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ E 1 R :=
  step0 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
theorem io3 (hR : Big R) (h : g ≤ R) : Fintype.card (SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g) ≤ E 1 R :=
  step0 hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelEffective.Le.atom (by with_reducible assumption) | exact SiegelEffective.LeR.at' (by with_reducible assumption) (by positivity) | exact SiegelEffective.LeR.sqrt (by with_reducible assumption) | (with_reducible first | apply SiegelEffective.Le.add | apply SiegelEffective.Le.mul | apply SiegelEffective.Le.pow | apply SiegelEffective.Le.fact | apply SiegelEffective.LeR.cast | apply SiegelEffective.LeR.add | apply SiegelEffective.LeR.mul | apply SiegelEffective.LeR.pow | apply SiegelEffective.LeR.div | apply SiegelEffective.LeR.sub | apply SiegelEffective.LeR.abs | apply SiegelEffective.LeR.log | apply SiegelEffective.LeR.inv_mul | apply SiegelEffective.LeR.inv_pow | apply SiegelEffective.LeR.inv_div) | exact SiegelEffective.Le.num | exact SiegelEffective.LeR.num)
theorem tw_step {r a : ℕ} (hR : Big R) (h : Le 99 (powerTower (99 * r) R) a) : a ≤ powerTower (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← tw_tw]; exact h (hR.tw _)
theorem tw_le_E2 (h : n ≤ E 1 R) : powerTower n R ≤ E 2 R := (tw_mono_left h R).trans (tw_mono _ (le_E 1 R))
theorem good_big (G : Good g M R) : Big R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((tw_mono_left (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((le_tw _ _).trans h)⟩
  exact (show 65536 = powerTower 2 4 by norm_num [powerTower]).trans_le (tw_mono 2 (by omega))
theorem good_data (G : Good g M R) : ∃ c C δ : ℝ, c = 1 / N.red g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (QuarterTransversals g M) ∧
    (∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : Pt g, Reduced c τ → (∃ i, δ ≤ ‖thetaNull₂ M τ i‖) ∧ (∀ i, ‖thetaNull₂ M τ i‖ ≤ C) ∧
      ∀ T ∈ QuarterTransversals g M, ‖∏ i ∈ T, thetaNull₂ M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (good_big G).1.inv_one
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.red_pos g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end SiegelEffective
