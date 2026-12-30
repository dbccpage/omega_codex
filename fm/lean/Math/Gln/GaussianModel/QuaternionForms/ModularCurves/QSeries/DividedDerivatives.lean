import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.GaussNorm

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset
open scoped NNReal Nat

def binom (h n : ℕ) : Ser →+ Ser := tw fun α => Ring.choose (α * h : ℂ) n

@[simp] theorem binom_zero (h : ℕ) (F : Ser) : binom h 0 F = F := by ext; simp [binom]

theorem binom_succ (h n : ℕ) (F : Ser) : binom h (n + 1) F = C (n + 1 : ℂ)⁻¹ * (C (h : ℂ) * der (binom h n F) - C (n : ℂ) * binom h n F) := by
  ext α
  have := Ring.choose_smul_choose (α * h : ℂ) n.le_succ
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_succ, Nat.add_sub_cancel_left, Ring.choose_one_right] at this
  simp only [coeff_C_mul, coeff_sub, coeff_der, binom, coeff_tw]
  rw [eq_inv_mul_iff_mul_eq₀ n.cast_add_one_ne_zero]
  linear_combination F.coeff α * this

def taylor (h : ℕ) : Ser →* PowerSeries Ser where
  toFun F := .mk (binom h · F)
  map_one' := PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mk, ← C_one, binom, tw_C]; cases n <;> simp
  map_mul' F G := PowerSeries.ext fun n => by
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact tw_mul _ _ _ (fun α β => by rw [Rat.cast_add, add_mul, Ring.add_choose_eq _ (.all _ _)]) F G

theorem coeff_iterate_der (n : ℕ) (F : Ser) (α : ℚ) : (der^[n] F).coeff α = α ^ n * F.coeff α := by
  induction n with
  | zero => simp
  | succ n e => rw [Function.iterate_succ_apply', coeff_der, e]; ring

theorem mul_tw_mem {R : Subring Ser} {c w : Ser} (hR : ∀ a, C a ∈ R) (h : ∀ n, c * der^[n] w ∈ R) (Φ : Polynomial ℂ) :
    c * tw (fun α => Φ.eval α) w ∈ R := by
  induction Φ using Polynomial.induction_on' with
  | add _ _ p q => convert add_mem p q using 1; rw [← mul_add]; congr 1; ext; simp [add_mul]
  | monomial n a =>
    convert mul_mem (hR a) (h n) using 1; rw [mul_left_comm]; congr 1; ext
    rw [coeff_C_mul, coeff_iterate_der]; simp [mul_assoc]

def derBy (z F : Ser) : Ser := der F / der z

theorem derBy_eval {z : Ser} (hz : der z ≠ 0) (Q : Polynomial ℂ) (n : ℕ) :
    (derBy z)^[n] (Q.eval₂ C z) = (Polynomial.derivative^[n] Q).eval₂ C z :=
  (Function.Semiconj.iterate_right (f := Polynomial.eval₂ C z) (fun Q => by simp [derBy, der_eval, hz]) n Q).symm

namespace Place
variable (P : Place) {F z : Ser} {r : ℝ≥0}

def fractions : Subring Ser where
  carrier := {F | ∃ b ∈ P.bdd, b ≠ 0 ∧ P.GaussNormLe₂ (P.norm b) (b * F)}
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using P.le_zero⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using le_norm (one_mem P.bdd)⟩
  neg_mem' := fun ⟨b, m, n, h⟩ => ⟨b, m, n, by convert h.neg using 1; ring⟩
  add_mem' := fun ⟨b, m, n, h⟩ ⟨b', m', n', h'⟩ => ⟨b * b', mul_mem m m', mul_ne_zero n n', by
    rw [norm_mul m m']; convert (h.mul (le_norm m')).add ((le_norm m).mul h') using 1; ring⟩
  mul_mem' := fun ⟨b, m, n, h⟩ ⟨b', m', n', h'⟩ => ⟨b * b', mul_mem m m', mul_ne_zero n n', by
    rw [norm_mul m m', mul_mul_mul_comm]; exact h.mul h'⟩

variable {P}

theorem GaussNormLe₂.binom (h : P.GaussNormLe₂ r F) (n : ℕ) : P.GaussNormLe₂ r (binom P.h n F) := h.tw fun α k => by
  obtain ⟨m, e⟩ := mem_grid.1 h.mem α k
  have e : (α : ℂ) * P.h = Int.castRingHom ℂ m := by rw [eq_intCast]; exact mod_cast e
  rw [e, ← Ring.map_choose]; exact val_int _ _

private theorem mem_bdd_aux {w b c : Ser} {m : ℕ} (hw : w ∈ grid P.h) (hm : P.v m = 1) (hb : b ∈ P.bdd) (nb : b ≠ 0) (hg : b * w ^ m ∈ P.bdd)
    (nc : c ≠ 0) (hc : ∀ n, c * der^[n] w ∈ P.bdd) {a : ℂ} (lw : Lead w 0 a) : w ∈ P.bdd := by
  obtain rfl | nw := eq_or_ne w 0; · exact zero_mem _
  let Y : Ser →* HahnSeries ℕ Ser := toPowerSeries.symm.toMonoidHom.comp (PowerSeries.C.toMonoidHom.comp invMonoidHom * taylor P.h)
  have cY (F n) : (Y F).coeff n = F⁻¹ * binom P.h n F := (coeff_toPowerSeries_symm (R := Ser)).trans (by simp [taylor])
  have lY {F} (n : F ≠ 0) : Lead (Y F) 0 1 := ⟨by simp, by simp [cY, n]⟩
  have mY {F} (n : F ≠ 0) (h : F ∈ P.bdd) : Y F ∈ within ℕ P.fractions := fun i =>
    ⟨F, h, n, by rw [cY, mul_inv_cancel_left₀ n]; exact (le_norm h).binom i⟩
  have nm : m ≠ 0 := by rintro rfl; simp at hm
  have key := mem_within_of_pow (S := P.fractions) (m := m) (lY nw) (lY nb) (one_mem _) ⟨C (m : ℂ)⁻¹, ⟨C 1, P.C_mem 1, by simp, by
    rw [norm_C, ← map_mul]; exact (P.le_C _).mono (by simp [hm])⟩, by rw [map_inv₀, map_natCast]; simp [nm]⟩ (mY nb hb)
    (by simpa only [map_mul, map_pow] using mY (mul_ne_zero nb (pow_ne_zero m nw)) hg)
  have bd (n) : ∀ k, c * der^[k] (binom P.h n w) ∈ P.bdd := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro k
      convert mul_mem (P.C_mem (n + 1)⁻¹) (sub_mem (mul_mem (P.C_mem P.h) (ih (k + 1))) (mul_mem (P.C_mem n) (ih k))) using 1
      simp only [mul_left_comm (C _) c, ← mul_sub]
      congr 1; ext α
      simp only [coeff_iterate_der, binom_succ, coeff_C_mul, coeff_sub, coeff_der]; ring
  have le (n) : P.GaussNormLe₂ (P.norm (c * w)) (c * binom P.h n w) := by
    obtain ⟨d, hd, nd, l⟩ := key n
    have := (l.mul (le_norm (F := c * w) (hc 0))).norm_le
    rw [show d * (Y w).coeff n * (c * w) = d * (c * binom P.h n w) by rw [cY]; field_simp, norm_mul (G := c * binom P.h n w) hd (bd n 0)] at this
    exact (le_norm (bd n 0)).mono (le_of_mul_le_mul_left this (norm_pos hd nd))
  refine ⟨P.norm (c * w) / P.v c.leadingCoeff, hw, fun α => ?_⟩
  by_cases e : w.coeff α = 0; · simp [e]
  have nat {α} (e : w.coeff α ≠ 0) : ∃ n : ℕ, α * P.h = n ∧ (α * P.h : ℂ) = n := by
    obtain ⟨n, k⟩ := mem_grid.1 hw α e
    lift n to ℕ using by have := lw.le e; exact_mod_cast (by rw [← k]; positivity : (0 : ℚ) ≤ n)
    exact ⟨n, mod_cast k, mod_cast k⟩
  obtain ⟨n, k, k'⟩ := nat e
  have l : Lead (binom P.h n w) α (w.coeff α) := ⟨fun β l => by
    by_cases e : w.coeff β = 0; · simp [binom, e]
    obtain ⟨i, j, j'⟩ := nat e
    have : (i : ℚ) < n := by have := P.h_ne; rw [← j, ← k]; gcongr
    simp [binom, j', Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.cast_lt.1 this)], by simp [binom, k', Ring.choose_natCast]⟩
  rw [le_div_iff₀' (P.v.pos_iff.2 (leadingCoeff_ne_zero.2 nc)), ← map_mul, ← ((lead_order c).mul l).eq]
  exact (le n).le _

theorem mem_bdd_of_pow {w b c : Ser} {m : ℕ} (hw : w ∈ grid P.h) (hm : P.v m = 1) (hb : b ∈ P.bdd) (nb : b ≠ 0) (hg : b * w ^ m ∈ P.bdd)
    (nc : c ≠ 0) (hc : ∀ n, c * der^[n] w ∈ P.bdd) : w ∈ P.bdd := by
  obtain rfl | nw := eq_or_ne w 0; · exact zero_mem _
  let q : Ser := single w.order 1
  have nq : q ≠ 0 := single_ne_zero one_ne_zero
  have hq : P.GaussNormLe₂ 1 q := ⟨grid_of_support hw fun α e => coeff_single_of_ne (by rintro rfl; simp [nw] at e), fun α => by
    by_cases e : α = w.order <;> simp [q, e]⟩
  have iq : q⁻¹ ∈ P.bdd := ⟨1, hq.inv (lead_single _ _) (map_one _)⟩
  rw [← mul_inv_cancel_left₀ nq w]
  refine mul_mem ⟨1, hq⟩ (mem_bdd_aux (mul_mem (inv_mem hq.mem) hw) hm hb nb ?_ (mul_ne_zero nc nq) (fun n => ?_)
    (neg_add_cancel w.order ▸ ((lead_single w.order 1).inv one_ne_zero).mul (lead_order w)))
  · rw [mul_pow, mul_left_comm]; exact mul_mem (pow_mem iq m) hg
  · convert mul_tw_mem P.C_mem hc ((.X - .C (w.order : ℂ)) ^ n) using 1
    rw [mul_assoc]; congr 1; ext
    simp [q, coeff_single_mul, coeff_iterate_der]

theorem GaussNormLe₂.derBy (hz : P.GaussNormLe₂ 1 z) (nz : Modular.der z ≠ 0) (iz : P.GaussNormLe₂ 1 (Modular.der z)⁻¹) (h : P.GaussNormLe₂ r F) (n : ℕ) :
    P.GaussNormLe₂ r ((derBy z)^[n] F / n !) := by
  let E (n : ℕ) (F : Ser) := (Modular.derBy z)^[n] F / (n ! : Ser)
  have dE (n F) : Modular.der (E n F) = (n + 1) * Modular.der z * E (n + 1) F := by
    have : (n ! : Ser) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have := n.cast_add_one_ne_zero (R := Ser)
    have e : Modular.der (n ! : Ser)⁻¹ = 0 := by rw [← map_natCast C, ← map_inv₀, der_C]
    simp only [E, Function.iterate_succ_apply', Modular.derBy, div_eq_mul_inv, der_mul, e, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_zero, add_zero]
    field_simp
  have Ez (n k : ℕ) : E n (z ^ k) = k.choose n * z ^ (k - n) := by
    have := derBy_eval nz (.X ^ k) n
    simp only [Polynomial.eval₂_X_pow, Polynomial.iterate_derivative_X_pow_eq_natCast_mul, Polynomial.eval₂_mul, Polynomial.eval₂_natCast] at this
    simp [E, this, Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, n.factorial_ne_zero]
  have ex (n : ℕ) : ∃ a : ℕ → Ser, a n = (P.h * Modular.der z) ^ n ∧ (∀ i > n, a i = 0) ∧ ∀ F, Modular.binom P.h n F = ∑ i ∈ range (n + 1), a i * E i F := by
    induction n with
    | zero => exact ⟨Pi.single 0 1, by simp, fun i l => by simp [l.ne'], by simp [E]⟩
    | succ n ih =>
      obtain ⟨a, t, v, e⟩ := ih
      have := n.cast_add_one_ne_zero (R := Ser)
      refine ⟨fun i => (n + 1 : Ser)⁻¹ * (P.h * Modular.der (a i) - n * a i + i * a (i - 1) * (P.h * Modular.der z)), ?_, fun i l => ?_, fun F => ?_⟩
      · simp [v, t, mul_assoc, this, pow_succ]
      · simp [v i (by omega), v (i - 1) (by omega)]
      · simp only [mul_assoc (n + 1 : Ser)⁻¹, ← mul_sum, binom_succ, map_inv₀, map_add, map_natCast, map_one, add_mul, sum_add_distrib]
        rw [sum_range_succ _ (n + 1), sum_range_succ' _ (n + 1), e]
        congr 1
        simp only [v _ n.lt_add_one, map_zero, mul_zero, sub_zero, zero_mul, add_zero, Nat.cast_zero, map_sum, mul_sum, ← sum_sub_distrib,
          ← sum_add_distrib, der_mul, dE, Nat.add_sub_cancel, Nat.cast_succ]
        exact sum_congr rfl fun _ _ => by ring
  change P.GaussNormLe₂ r (E n F)
  clear_value E
  induction n using Nat.strong_induction_on generalizing r F with | _ n ih
  obtain ⟨a, t, -, e⟩ := ex n
  have ha (k) (l : k < n) : P.GaussNormLe₂ 1 (a k) := by
    induction k using Nat.strong_induction_on with | _ k ih
    have := e (z ^ k)
    rw [← sum_subset (range_mono (by omega : k + 1 ≤ n + 1)) fun i _ n => by simp [Ez, Nat.choose_eq_zero_of_lt (show k < i by simpa using n)],
      sum_range_succ, Ez] at this
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one] at this
    rw [← sub_eq_of_eq_add' this]
    exact (GaussNormLe₂.binom (P.int.pow_mem hz k) n).sub (.sum fun i hi => (ih i (mem_range.1 hi) ((mem_range.1 hi).trans l)).smul
      (Ez i k ▸ P.int.mul_mem (natCast_mem _ _) (P.int.pow_mem hz _)))
  have := GaussNormLe₂.smul (P.int.pow_mem (GaussNormLe₂.smul ((P.le_C (P.h : ℂ)⁻¹).mono (by simp [P.unit])) iz) n)
    ((h.binom n).sub (.sum (t := range n) fun i hi => (ha i (mem_range.1 hi)).smul (ih i (mem_range.1 hi) h)))
  rwa [e, sum_range_succ, add_sub_cancel_left, t, map_inv₀, map_natCast, ← mul_inv, inv_pow, inv_mul_cancel_left₀ (by simp [nz, P.h_ne])] at this

end Place
end QuaternionForms.Modular
