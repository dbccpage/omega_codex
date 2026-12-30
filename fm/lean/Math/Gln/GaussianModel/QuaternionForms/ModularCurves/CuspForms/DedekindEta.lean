import Mathlib

noncomputable section
namespace QuaternionForms.Modular.Forms
open Complex ModularForm
open scoped Real NumberTheorySymbols

variable {a b c d : ℤ} {z : ℂ}

def zeta (n : ℤ) : ℂ := exp (n * (π * I / 12))

theorem zeta_add (m n : ℤ) : zeta (m + n) = zeta m * zeta n := by simp [zeta, add_mul, exp_add]

theorem zeta_congr {m n : ℤ} (h8 : (m : ZMod 8) = n) (h3 : (m : ZMod 3) = n) : zeta m = zeta n := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h8 h3
  obtain ⟨k, rfl⟩ : ∃ k, m = n + 24 * k := ⟨(m - n) / 24, by omega⟩
  exact exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩

theorem zeta_twelve (n : ℕ) : zeta (12 * n) = (-1) ^ n := by rw [← exp_pi_mul_I, ← exp_nat_mul, zeta]; congr 1; push_cast; ring

def root (z : ℂ) : ℂ := exp (log z / 2) * zeta (-3)

theorem root_sq (hz : z ≠ 0) : zeta 6 * root z * root z = z := by
  conv_rhs => rw [← exp_log hz]
  simp only [root, zeta, ← exp_add]; congr 1; push_cast; ring

theorem eta_add (z : ℂ) (k : ℤ) : η (z + k) = zeta k * η z := by
  have h1 : Function.Periodic.qParam 1 (z + k) = Function.Periodic.qParam 1 z := exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
  have h2 : Function.Periodic.qParam 24 (z + k) = zeta k * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, zeta, ← exp_add]; congr 1; push_cast; ring
  simp only [ModularForm.eta, eta_q, h1, h2, mul_assoc]

theorem ne_of_im (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz

theorem eta_inv (hz : 0 < z.im) : η (-1 / z) = root z * η z := by
  refine (eta_comp_eq_csqrt_I_inv hz).trans ?_
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← mul_assoc, root, zeta, Complex.sqrt, cpow_def_of_ne_zero (ne_of_im hz),
    cpow_def_of_ne_zero I_ne_zero, log_I, ← exp_neg, ← exp_add]
  congr 2; push_cast; ring

theorem log_mul_of_im {x y : ℂ} (hx : 0 < x.im) (hy : y.im < 0) : log (x * y) = log x + log y :=
  log_mul (ne_of_im hx) (by rintro rfl; simp at hy)
    ⟨by linarith [arg_nonneg_iff.2 hx.le, neg_pi_lt_arg y], by linarith [arg_neg_iff.2 hy, arg_le_pi x]⟩

theorem root_mul {x y : ℂ} {s : ℤ} (hs : s = 1 ∨ s = -1) (hy : 0 < y.im) (hz : 0 < z.im) (h : x = z * (s * y⁻¹)) :
    root x * root y = zeta (-3 * s) * root z ∨ x.im ≤ 0 := by
  have h0 : y⁻¹.im < 0 := by simpa [neg_div] using div_pos hy (normSq_pos.2 (ne_of_im hy))
  have e := log_mul_of_im hz h0
  rw [log_inv _ (by simp [arg_eq_pi_iff, hy.ne'])] at e
  refine or_iff_not_imp_right.2 fun hx => ?_
  simp only [root, zeta, ← exp_add]
  congr 1
  rcases hs with rfl | rfl
  · rw [h, Int.cast_one, one_mul, e]; push_cast; ring
  · have : log (-x) = log x - π * I := by simp [log, arg_neg_eq_arg_sub_pi_of_im_pos (not_le.1 hx)]; ring
    rw [show z * y⁻¹ = -x by simp [h], this] at e
    push_cast; linear_combination e / 2

theorem im_moebius (h : a * d - b * c = 1) (hz : 0 < z.im) : 0 < ((a * z + b) / (c * z + d)).im := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![a, b; c, d], by simpa⟩
  have := (γ • (⟨z, hz⟩ : UpperHalfPlane)).2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at this
  simpa [γ] using this

theorem den_moebius (h : a * d - b * c = 1) (hz : 0 < z.im) : c * z + d ≠ 0 := (div_ne_zero_iff.1 (ne_of_im (im_moebius h hz))).2

def EtaLaw (a b : ℤ) (c : ℕ) (d : ℤ) : Prop := ∀ z : ℂ, 0 < z.im →
  η ((a * z + b) / (c * z + d)) = J(d | c) * zeta ((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c + 3) * root (c * z + d) * η z

theorem EtaLaw.shift {c : ℕ} (h : EtaLaw a b c d) (hc : Odd c) (hd : a * d - b * c = 1) (k : ℤ) : EtaLaw a (b + a * k) c (d + c * k) := fun z hz => by
  have e := h (z + k) (by simpa)
  rw [show c * (z + k) + d = c * z + (d + c * k : ℤ) by push_cast; ring, show a * (z + k) + b = a * z + (b + a * k : ℤ) by push_cast; ring] at e
  have : (a + (d + c * k)) * c - (b + a * k) * (d + c * k) * (c ^ 2 - 1) - 3 * c + 3 =
      (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c + 3 + k - c * (c ^ 2 - 1) * (k * (2 * b + k * a)) := by linear_combination -k * ((c : ℤ) ^ 2 - 1) * hd
  have h3 : ∀ c : ZMod 3, c * (c ^ 2 - 1) = 0 := by decide
  have h8 : (c : ZMod 8) ^ 2 = 1 := by obtain ⟨u, rfl⟩ := hc; push_cast; generalize (u : ZMod 8) = u; revert u; decide
  have drop (m n : ℤ) : zeta (m - c * (c ^ 2 - 1) * n) = zeta m := zeta_congr (by simp [h8]) (by push_cast; rw [h3]; simp)
  rw [e, eta_add, jacobiSym.mod_left' (Int.add_mul_emod_self_left d c k), this, drop, zeta_add _ k]
  ring

theorem EtaLaw.flip {c e : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (h : EtaLaw a b c (s * e)) (hc : Odd c) (he : Odd e) (hd : a * (s * e) - b * c = 1) :
    EtaLaw (s * b) (-s * a) e (-s * c) := fun z hz => by
  have h0 := ne_of_im hz
  have hz' : 0 < (-1 / z).im := by simpa using im_moebius (a := 0) (b := -1) (c := 1) (d := 0) rfl hz
  have e1 : c * (-1 / z) + (s * e : ℤ) = (e * z + (-s * c : ℤ)) * (s * z⁻¹) := by rcases hs with rfl | rfl <;> push_cast <;> field
  have e2 : a * (-1 / z) + b = ((s * b : ℤ) * z + (-s * a : ℤ)) * (s * z⁻¹) := by rcases hs with rfl | rfl <;> push_cast <;> field
  have r := (root_mul hs hz (by simpa using mul_pos (Nat.cast_pos.2 he.pos) hz) e1).resolve_right
    (by simpa using mul_pos (Nat.cast_pos.2 hc.pos) hz')
  rw [← mul_div_mul_right _ _ (show s * z⁻¹ ≠ 0 by simp [h0]; omega), ← e1, ← e2, h _ hz', eta_inv hz, mul_assoc, ← mul_assoc (root _), r]
  simp only [← mul_assoc]
  congr 2
  have neg {n : ℕ} (h : Odd n) (x : ℤ) : J(-x | n) = (-1) ^ (n / 2) * J(x | n) := by rw [jacobiSym.neg _ h, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.1 h)]
  have qr := jacobiSym.quadratic_reciprocity he hc
  have n1 := neg hc e
  have n2 := neg he c
  have hc := (Nat.two_mul_div_two_add_one_of_odd hc).symm
  have he := (Nat.two_mul_div_two_add_one_of_odd he).symm
  generalize c / 2 = u, e / 2 = v at *
  have cast (n : ℕ) := congrArg (Int.cast (R := ZMod n)) hd
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_neg, neg_one_mul, n1, n2, qr, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← zeta_twelve, mul_comm _ (J(c | e) : ℂ), mul_left_comm _ (J(c | e) : ℂ), mul_assoc, ← zeta_add] <;> refine congrArg _ (zeta_congr ?_ ?_)
  all_goals first
    | show (_ : ZMod 8) = _
      have k := cast 8
      revert k; rw [hc, he]; push_cast
      generalize (a : ZMod 8) = a, (b : ZMod 8) = b, (u : ZMod 8) = u, (v : ZMod 8) = v
      revert a b u v; decide +kernel
    | show (_ : ZMod 3) = _
      have k := cast 3
      revert k; rw [hc, he]; push_cast
      generalize (a : ZMod 3) = a, (b : ZMod 3) = b, (u : ZMod 3) = u, (v : ZMod 3) = v
      revert a b u v; decide +kernel

theorem etaLaw {c : ℕ} (hc : Odd c) (hd : a * d - b * c = 1) : EtaLaw a b c d := by
  induction c using Nat.strong_induction_on generalizing a b d with | _ c ih =>
  suffices ∃ k, EtaLaw a (b - a * k) c (d - c * k) from
    let ⟨k, h⟩ := this; by simpa using h.shift hc (by linear_combination hd) k
  rcases eq_or_ne c 1 with rfl | h1
  · refine ⟨d, fun z hz => ?_⟩
    have : (a * z + (-1 : ℤ)) / z = -1 / z + a := by have := ne_of_im hz; push_cast; field
    simp only [show b - a * d = -1 by omega, Nat.cast_one, one_mul, sub_self, Int.cast_zero, add_zero, this]
    simp [eta_add, eta_inv hz, mul_assoc]
  have pos := hc.pos
  have h0 : d % c ≠ 0 := fun h => h1 <| Nat.dvd_one.1 <| Int.natCast_dvd_natCast.1 <|
    ((((Int.dvd_of_emod_eq_zero h).mul_left a).sub (dvd_mul_left _ b))).trans hd.dvd
  obtain ⟨k, s, e, hs, he, lt, h⟩ : ∃ (k s : ℤ) (e : ℕ), (s = 1 ∨ s = -1) ∧ Odd e ∧ e < c ∧ d - c * k = -s * e := by
    have := Int.emod_nonneg d (b := c) (by omega)
    have := Int.emod_lt_of_pos d (b := c) (by omega)
    have := Int.emod_def d c
    simp only [Nat.odd_iff] at hc ⊢
    by_cases h : d % c % 2 = 1
    · exact ⟨d / c, -1, (d % c).toNat, by omega⟩
    · exact ⟨d / c + 1, 1, (c - d % c).toNat, by rw [mul_add]; omega⟩
  have hd' : -s * (b - a * k) * (s * c) - s * a * e = 1 := by rcases hs with rfl | rfl <;> linear_combination hd - a * h
  have := (ih e lt he hd').flip hs he hc hd'
  exact ⟨k, by rcases hs with rfl | rfl <;> simpa [h] using this⟩

def etaPair (z : ℂ) : ℂ := η z * η (23 * z)

def PairLaw (a b c d : ℤ) : Prop := ∀ z : ℂ, 0 < z.im → etaPair ((a * z + b) / (23 * c * z + d)) = J(d | 23) * (23 * c * z + d) * etaPair z

theorem pairLaw_pos {c : ℕ} (hc : Odd c) (hd : a * d - b * (23 * c) = 1) : PairLaw a b c d := fun z hz => by
  have h1 := etaLaw (c := 23 * c) (Odd.mul (by decide) hc) hd z hz
  have h2 := etaLaw (a := a) (b := 23 * b) (d := d) hc (by linarith) (23 * z) (by simpa)
  have sq : (J(d | c) : ℂ) ^ 2 = 1 := mod_cast jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 ⟨a, -23 * b, by linarith⟩)
  have r := root_sq (den_moebius hd hz)
  rw [zeta_congr (m := 6) (n := ((a + d) * (23 * c) - b * d * ((23 * c) ^ 2 - 1) - 3 * (23 * c) + 3) + ((a + d) * c - 23 * b * d * (c ^ 2 - 1) - 3 * c + 3))
    (by push_cast; rw [show (23 : ZMod 8) = -1 from rfl]; ring) (by push_cast; rw [show (23 : ZMod 3) = -1 from rfl]; ring), zeta_add] at r
  rw [jacobiSym.mul_right' _ (by simp) hc.pos.ne'] at h1
  push_cast at h1 h2 r ⊢
  rw [show (c : ℂ) * (23 * z) = 23 * c * z by ring, show a * (23 * z) + 23 * b = 23 * (a * z + b) by ring, mul_div_assoc] at h2
  rw [etaPair, h1, h2, etaPair]
  conv_rhs => rw [← r, ← one_mul (η z), ← sq]
  ring

theorem pairLaw_odd (hc : Odd c) (hd : a * d - b * (23 * c) = 1) : PairLaw a b c d := by
  obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg
  · exact pairLaw_pos (mod_cast hc) hd
  intro z hz
  have := pairLaw_pos (a := -a) (b := -b) (c := c) (d := -d) (by simpa using hc) (by linarith) z hz
  rw [← neg_div_neg_eq, jacobiSym.neg _ (by decide), show ZMod.χ₄ (23 : ℕ) = -1 by decide] at this
  push_cast at this ⊢
  ring_nf at this ⊢
  exact this

theorem pairLaw (hd : a * d - b * (23 * c) = 1) : PairLaw a b c d := by
  rcases c.even_or_odd.symm with hc | hc
  · exact pairLaw_odd hc hd
  intro z hz
  have ha : Odd a := (Int.odd_mul.1 (sub_eq_iff_eq_add.1 hd ▸ ((hc.mul_left 23).mul_left b).one_add)).1
  have hd' : a * (23 * b + d) - b * (23 * (a + c)) = 1 := by linarith
  have h1 := pairLaw_odd (ha.add_even hc) hd' z hz
  have h2 := pairLaw_odd (a := 1) (b := 0) (d := 1) odd_one rfl _ (im_moebius hd hz)
  have n1 := den_moebius hd hz
  have n2 := den_moebius hd' hz
  rw [jacobiSym.mod_left' (a₂ := d) (by omega)] at h1
  push_cast at h1 h2 n1 n2
  have e : 23 * ((a * z + b) / (23 * c * z + d)) + 1 = (23 * (a + c) * z + (23 * b + d)) / (23 * c * z + d) := by
    rw [← mul_div_assoc, div_add_one n1]; congr 1; ring
  simp only [one_mul, mul_one, add_zero, e, div_div_div_cancel_right₀ n1, h1, jacobiSym.one_left, Int.cast_one] at h2
  rw [div_mul_eq_mul_div, eq_div_iff n1] at h2
  exact mul_left_cancel₀ n2 (by linear_combination -h2)

theorem etaPair_inv : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → etaPair (-1 / (23 * z)) = κ * z * etaPair z := by
  have h6 : zeta 6 ≠ 0 := exp_ne_zero _
  refine ⟨exp (Real.log 23 / 2) / zeta 6, div_ne_zero (exp_ne_zero _) h6, fun z hz => ?_⟩
  have : root (23 * z) = exp (Real.log 23 / 2) * root z := by
    rw [root, ← ofReal_ofNat 23, log_ofReal_mul (by simp) (ne_of_im hz), add_div, exp_add, mul_assoc, root]
  rw [etaPair, show 23 * (-1 / (23 * z)) = -1 / z by ring, eta_inv hz, eta_inv (by simpa), this, etaPair]
  have r := root_sq (ne_of_im hz)
  grind

end QuaternionForms.Modular.Forms
