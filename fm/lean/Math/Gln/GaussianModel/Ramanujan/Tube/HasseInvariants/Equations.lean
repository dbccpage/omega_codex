import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Invariants

noncomputable section
namespace RamanujanBound.Tube.Hasse
open Setup Setup.Gauge RamanujanBound.Witt Finset
variable (𝔖 : Setup) {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

def common : ℕ := (𝔖.F.q ^ 𝔖.m).factorial
def total : ℕ := (𝔖.m + 1) * ((𝔖.F.q - 1) * common 𝔖)
def power (a : ℕ) : ℕ := total 𝔖 / (𝔖.F.q ^ (a + 1) - 1)

theorem common_pos : 0 < (𝔖.F.q - 1) * common 𝔖 := mul_pos (Nat.sub_pos_of_lt 𝔖.F.one_lt_q) (Nat.factorial_pos _)

variable {𝔖} (x : 𝔖.Display S) (h : 𝔖.Gauge S) (c : S →ₐ[𝔖.k] S') {a b j : ℕ}

theorem mul_power (l : a < 𝔖.m) : (𝔖.F.q ^ (a + 1) - 1) * power 𝔖 a = total 𝔖 :=
  Nat.mul_div_cancel' (((Nat.dvd_factorial (Nat.sub_pos_of_lt (one_lt_pow₀ 𝔖.F.one_lt_q a.succ_ne_zero))
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_right 𝔖.F.one_lt_q.le l))).mul_left _).mul_left _)

theorem power_ne_zero (l : a < 𝔖.m) : power 𝔖 a ≠ 0 := right_ne_zero_of_mul ((mul_power l).trans_ne (mul_pos 𝔖.m.succ_pos (common_pos 𝔖)).ne')

def comb (j : ℕ) : S := unit x ^ common 𝔖 * ∑ i ∈ antidiagonal j, least x i.1 ^ power 𝔖 i.1 * most x i.2 ^ power 𝔖 i.2

@[simp] theorem comb_map : comb (x.map c) j = c (comb x j) := by simp [comb]

theorem least_congr (J : Ideal S) (z : ∀ i < a, least x i ∈ J) :
    least (h • x) a - bar (lin₁ h⁻¹) 0 0 ^ (𝔖.F.q ^ (a + 1) - 1) * least x a ∈ J := by
  have := least_smul (x.map (Ideal.Quotient.mkₐ _ J)) (.map (Ideal.Quotient.mkₐ _ J) h) (a := a) (by simpa [Ideal.Quotient.eq_zero_iff_mem])
  rw [← Display.map_smul, least_map, least_map] at this
  exact Ideal.Quotient.eq.1 this

theorem most_congr (J : Ideal S) (z : ∀ i < a, most x i ∈ J) : most (h • x) a - bar (lin₀ h) 0 0 ^ (𝔖.F.q ^ (a + 1) - 1) * most x a ∈ J := by
  have := most_smul (x.map (Ideal.Quotient.mkₐ _ J)) (.map (Ideal.Quotient.mkₐ _ J) h) (a := a) (by simpa [Ideal.Quotient.eq_zero_iff_mem])
  rw [← Display.map_smul, most_map, most_map] at this
  exact Ideal.Quotient.eq.1 this

theorem comb_smul (l : j < 𝔖.m) (d : Deep x j) : comb (h • x) j = (char h).1 ^ ((𝔖.F.q - 1) * common 𝔖) * comb x j := by
  have swap {u v w : S} (α β : ℕ) (n : β ≠ 0) (e : (u - v) * w = 0) : u ^ α * w ^ β = v ^ α * w ^ β := by
    simpa only [e, zero_dvd_iff, sub_mul (u ^ α), sub_eq_zero] using mul_dvd_mul (sub_dvd_pow_sub_pow u v α) (dvd_pow_self w n)
  simp only [comb, unit_smul, char_eq, mul_sum]
  refine sum_congr rfl fun (a, b) e => ?_
  obtain rfl : a + b = j := mem_antidiagonal.1 e
  have u := least_congr x h (a := a) (LinearMap.mulRight S (most x b)).ker fun i l => d i b (by omega)
  have v := most_congr x h (a := b) (LinearMap.mulRight S (least (h • x) a)).ker fun i l => by
    have := least_congr x h (a := a) (LinearMap.mulRight S (most x i)).ker fun k l => d k i (by omega)
    simpa [sub_mul, mul_assoc, d a i (by omega), mul_comm (most x i)] using this
  rw [mul_comm (least (h • x) _ ^ _), swap _ _ (power_ne_zero (a := a) (by omega)) v, mul_comm _ (least (h • x) _ ^ _), mul_pow _ (most x b),
    mul_left_comm (least (h • x) _ ^ _), swap _ _ (power_ne_zero (a := b) (by omega)) u]
  simp only [mul_pow, ← pow_mul, mul_power (𝔖 := 𝔖) (a := a) (by omega), mul_power (𝔖 := 𝔖) (a := b) (by omega), total]; ring

theorem pow_of_comb (l : j < 𝔖.m) (d : Deep x j) (z : comb x j = 0) (e : a + b ≤ j) : (least x a * most x b) ^ 𝔖.F.p ^ total 𝔖 = 0 := by
  obtain e | e := e.lt_or_eq
  · simp [d a b e]
  rw [comb, ((isUnit_unit x).pow _).mul_right_eq_zero] at z
  replace z := congr(least x a * most x b * $z)
  rw [mul_sum, sum_eq_single_of_mem (a, b) (by simpa), mul_zero, mul_mul_mul_comm, ← pow_succ', ← pow_succ'] at z
  · have le (a) : power 𝔖 a + 1 ≤ 𝔖.F.p ^ total 𝔖 := (Nat.div_le_self ..).trans_lt (Nat.lt_pow_self 𝔖.F.p_prime.one_lt)
    rw [mul_pow, ← zero_dvd_iff, ← z]; exact mul_dvd_mul (pow_dvd_pow _ (le a)) (pow_dvd_pow _ (le b))
  rintro ⟨a', b'⟩ e' n
  simp only [HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at e' n
  have : least x a * most x b * (least x a' * most x b') = 0 := by
    obtain k | k : a' < a ∨ b' < b := by omega
    · linear_combination least x a * most x b' * d a' b (by omega)
    · linear_combination least x a' * most x b * d a b' (by omega)
  rw [← zero_dvd_iff, ← this]
  exact mul_dvd_mul_left _ (mul_dvd_mul (dvd_pow_self _ (power_ne_zero (by omega))) (dvd_pow_self _ (power_ne_zero (by omega))))

end Hasse

namespace Setup
open Hasse RamanujanBound.Witt
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

@[irreducible] def weight (𝔖 : Setup) (j : Fin 𝔖.m) : ℕ := (𝔖.F.q - 1) * common 𝔖 * 𝔖.F.p ^ (total 𝔖 * j)

theorem weight_pos (𝔖 : Setup) (j : Fin 𝔖.m) : 0 < 𝔖.weight j := by unfold weight; exact mul_pos (common_pos 𝔖) (pow_pos 𝔖.F.p_pos _)

namespace Display

@[irreducible] def t (x : 𝔖.Display S) (j : Fin 𝔖.m) : S := comb x j ^ 𝔖.F.p ^ (total 𝔖 * j)

@[simp] theorem t_map (a : S →ₐ[𝔖.k] S') (x : 𝔖.Display S) (j : Fin 𝔖.m) : (x.map a).t j = a (x.t j) := by simp [t]

theorem t_congr {x y : 𝔖.Display S} (u : x.U = y.U) (v : x.V = y.V) : x.t = y.t := by ext; simp only [t, comb, unit, least, most, u, v]

theorem deep_of_t (x : 𝔖.Display S) {j : ℕ} (l : j ≤ 𝔖.m) (z : ∀ i : Fin 𝔖.m, i < j → x.t i = 0) :
    Deep (x.map (Ideal.Quotient.mkₐ _ (RingHom.ker (frob (𝔖.ι₀ S) (total 𝔖 * j))))) j := by
  induction j with
  | zero => simp [Deep]
  | succ j ih =>
    intro a b e
    have := pow_of_comb _ l (ih (by omega) fun i l => z i (by omega))
      (by simpa [Ideal.Quotient.eq_zero_iff_mem, t] using z ⟨j, l⟩ (by simp)) (Nat.le_of_lt_succ e)
    simpa only [least_map, most_map, ← map_mul, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, frob_apply,
      ← pow_mul, ← pow_add, mul_add_one, add_comm (total 𝔖)] using this

theorem t_smul (h : 𝔖.Gauge S) (x : 𝔖.Display S) (j : Fin 𝔖.m) :
    (h • x).t j - (Gauge.char h).1 ^ 𝔖.weight j * x.t j ∈ Ideal.span (x.t '' Set.Iio j) := by
  have char {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S) :
      (Gauge.char (Gauge.map a h)).1 = a (Gauge.char h) := by simp only [char_eq, map_mul, map_pow, AlgHom.map_det]; rfl
  let J := Ideal.span (x.t '' Set.Iio j)
  have := comb_smul _ (.map (Ideal.Quotient.mkₐ _ _) (.map (Ideal.Quotient.mkₐ _ J) h)) j.2 ((x.map (Ideal.Quotient.mkₐ _ J)).deep_of_t j.2.le fun i l =>
    (t_map ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, l, rfl⟩)))
  simp only [← map_smul, comb_map, char, ← map_pow, ← map_mul] at this
  replace this := (RingHom.sub_mem_ker_iff _).1 (Ideal.Quotient.eq.1 this)
  exact Ideal.Quotient.eq.1 (by simpa [t, weight, mul_pow, ← pow_mul] using this)

end Display
end Setup
end RamanujanBound.Tube
