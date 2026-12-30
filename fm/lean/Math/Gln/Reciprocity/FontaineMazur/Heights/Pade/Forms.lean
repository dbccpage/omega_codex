import Gln.Reciprocity.FontaineMazur.Heights.Pade.Sections
import Gln.Reciprocity.FontaineMazur.Heights.Divisor
import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix
import Gln.ForMathlib.Polynomial.ProjectiveLine.StandardNodes

open Finset Polynomial
noncomputable section
namespace FontaineMazurTheory.Heights

namespace PadeSections

open ParabolicBundle PadicInt
open scoped Nat

variable {R : Type} [CommRing R] {K : ℕ}

variable (R) in
def polar (K : ℕ) : R[X] →ₗ[R] Fin (K + 1) → R :=
  .pi fun i => ((i.1)! * (K - i)! : R) • lcoeff R i

theorem polar_jet (s : OnePoint R) (k : Fin (K + 1)) :
    polar R K ((s.elim X fun t => 1 + C t * X) ^ (K - k) * (s.elim 1 fun _ => X) ^ k.1) =
      ((k.1)! * (K - k)! : R) • jetMatrix s (K + 1) (K + 1) k := by
  ext i
  simp only [polar, LinearMap.pi_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul, Pi.smul_apply]
  cases s with
  | infty =>
    simp only [OnePoint.elim_infty, one_pow, mul_one, coeff_X_pow, jetMatrix_infty_apply, Fin.ext_iff,
      Fin.val_rev, Nat.add_sub_add_right]
    split_ifs with h
    · rw [h, Nat.sub_sub_self k.is_le]; ring
    · simp
  | coe t =>
    simp only [OnePoint.elim_some, jetMatrix_coe_apply, coeff_mul_X_pow']
    split_ifs with h
    · rw [show (1 + C t * X) ^ (K - k) = ((1 + X) ^ (K - k)).comp (C t * X) by simp, comp_C_mul_X_coeff,
        coeff_one_add_X_pow, ← Nat.choose_mul_factorial_mul_factorial h,
        ← Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right i.is_le k),
        Nat.sub_sub_sub_cancel_right h]
      push_cast
      ring
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 h)]

theorem abs_four_mul_drop_sub_tent_le_three {P t : ℕ} (ht : P = 4 * t + 1) {x : ℝ} (hx : 0 ≤ x) :
    |4 * drop P t ⌊x * P / 2⌋₊ - P * tent x| ≤ 3 := by
  have pos : (0 : ℝ) < P := by rw [ht]; positivity
  have lower := Nat.floor_le (by positivity : 0 ≤ x * P / 2)
  have upper := Nat.lt_floor_add_one (x * P / 2)
  have whole : ⌊x / 2⌋₊ = ⌊x * P / 2⌋₊ / P := by rw [← Nat.floor_div_natCast]; congr 1; field_simp
  generalize ⌊x * P / 2⌋₊ = u at *
  have eq : ((u % P : ℕ) + P * (u / P : ℕ) : ℝ) = u := by exact_mod_cast Nat.mod_add_div u P
  have value : (4 * drop P t u : ℝ) = max 0 (4 * t - |(4 * (u % P : ℕ) - 8 * t : ℝ)|) := by
    unfold drop
    generalize u % P = ρ
    have : (4 * (min (ρ - t) (3 * t - ρ) : ℕ) : ℤ) = max 0 (4 * t - |4 * (ρ : ℤ) - 8 * t|) := by
      rw [abs_eq_max_neg]; omega
    exact_mod_cast this
  have hP : (P : ℝ) = 4 * t + 1 := by exact_mod_cast ht
  rw [value, tent, mul_max_of_nonneg _ _ pos.le, mul_zero, max_comm 0, max_comm 0, Int.fract,
    ← natCast_floor_eq_intCast_floor (by positivity), whole]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  have near := abs_abs_sub_abs_le (4 * (u % P : ℕ) - 8 * t : ℝ) (4 * P * (x / 2 - (u / P : ℕ) - 1 / 2))
  have := abs_le.1 (near.trans (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ (2 : ℝ)))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * P)] at this
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {P : ℕ} [hP : Fact P.Prime]

def HasFlags (I : ℤ_[P]) (x : ℝ) (c : ℕ) {D : ℕ} (M : Matrix (Fin (D + 1)) (Fin (K + 1)) ℤ_[P]) : Prop :=
  ∀ v (i : Fin (D + 1)), ∃ z ∈ Submodule.span ℤ_[P]
    (jetMatrix (fourMarkedPoints ℤ_[P] v) (K + 1) (K + 1) '' {b | x * P * b.1 ≤ i.1 + K}), ∃ w,
      ∑ m, jetMatrix (.some (fourthRoot I v)) (D + 1) (D + 1) i m • M m = z + (P : ℤ_[P]) ^ c • w

theorem exists_forms {I : ℤ_[P]} (sq : I ^ 2 = -1) {x : ℝ} (hx : 0 ≤ x) (large : 2 * x + 5 < P) {j c : ℕ}
    (hK : K < P) (l : Fin (K + 1)) (hj : j < c) :
    ∃ (D : ℕ) (M : Matrix (Fin (D + 1)) (Fin (K + 1)) ℤ_[P]), HasFlags I x c M ∧
      D ≤ P * (2 * x * K - tent x * ((K - (l + j) : ℕ) - (l + j + 1 - c : ℕ))) + 11 * K ∧
      M 0 = (P : ℤ_[P]) ^ (c - 1 - j) • jetMatrix (.some I) (K + 1) (K + 1) l := by
  have five : 5 < P := by exact_mod_cast (by linarith : (5 : ℝ) < P)
  have sq' : toZMod I ^ 2 = -1 := by rw [← map_pow, sq, map_neg, map_one]
  obtain ⟨t, ht⟩ : ∃ t, P = 4 * t + 1 := ⟨P / 4, by
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq'
    have := hP.out.eq_two_or_odd
    omega⟩
  obtain ⟨h, half⟩ := (isUnit_natCast (P := P) (a := 2)
    (Nat.not_dvd_of_pos_of_lt two_pos (by omega))).exists_left_inv
  rw [Nat.cast_ofNat] at half
  have half' : toZMod h * 2 = 1 := by simpa [map_ofNat] using congrArg toZMod half
  have sqC : C I ^ 2 = -1 := by rw [← map_pow, sq, map_neg, map_one]
  have halfC : C h * 2 = 1 := by simpa [map_ofNat] using congrArg C half
  let Φ : Frame ℤ_[P] ℤ_[P][X] := ⟨fourthRoot I, 1 + C I * X, -1 + C I * X,
    fun v => (fourMarkedPoints ℤ_[P] v).elim X fun t => 1 + C t * X,
    fun v => (fourMarkedPoints ℤ_[P] v).elim 1 fun _ => X,
    fun v => ⟨![2, 1 + I, 1 - I, 2 * I] v, by
      fin_cases v <;> simp [coe_fourMarkedPoints, smul_eq_C_mul, map_ofNat] <;> grind⟩,
    fun v => by
      cases fourMarkedPoints ℤ_[P] v with
      | infty => exact ⟨I, -1, by simp [smul_eq_C_mul, add_comm]⟩
      | coe t => exact ⟨-1, I + t, by simp [smul_eq_C_mul]; ring⟩⟩
  have inj : (fun v => toZMod (fourthRoot I v)).Injective := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp <;> grind
  have lower := Nat.floor_le (by positivity : 0 ≤ x * P / 2)
  have upper := Nat.lt_floor_add_one (x * P / 2)
  have near := abs_four_mul_drop_sub_tent_le_three ht hx
  generalize ⌊x * P / 2⌋₊ = u at *
  obtain ⟨f, deg, value, jets⟩ := exists_section (u := u) Φ ht (fourthRoot_pow_four sq) inj
    (by exact_mod_cast (by nlinarith : (4 * (u + P) + 1 : ℝ) < P ^ 2)) (-I * h) (-I * h) hK l.is_le hj
  obtain ⟨e, inv⟩ := ((isUnit_factorial (P := P) (K := l) (by omega)).mul
    (isUnit_factorial (K := K - l) (by omega))).exists_left_inv
  refine ⟨f.natDegree, fun m => (e • polar _ K) (f.coeff m), fun v i => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, w, eq⟩ := jets v i
    refine ⟨(e • polar _ K) z, Submodule.mem_comap.1 (Submodule.span_le.2 ?_ hz), (e • polar _ K) w, ?_⟩
    · rintro _ ⟨a, b, sum, le, rfl⟩
      obtain rfl : a = K - b := by omega
      refine Submodule.smul_mem (Submodule.span _ _) e ?_
      rw [polar_jet _ ⟨b, by omega⟩]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      have : (b : ℝ) ≤ K := by exact_mod_cast (by omega)
      have : ((2 * u + 1) * b : ℝ) ≤ i.1 := by exact_mod_cast le
      show x * P * b ≤ _
      nlinarith [b.cast_nonneg (α := ℝ)]
    · simp only [← map_smul, ← map_add, ← map_sum]
      rw [← eq, ← jetMatrix_coe_mulVec _ (Nat.lt_succ_self _)]
      congr 1
      exact sum_congr rfl fun m _ => by simp [jetMatrix_coe_apply, smul_eq_C_mul, Φ]
  · have a : ((K - (l + j) : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega)
    have b : ((l + j + 1 - c : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega)
    have both := mul_le_mul near (abs_sub_le_of_nonneg_of_le (by positivity) a (by positivity) b)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at both
    have := (Nat.cast_le (α := ℝ)).2 deg
    push_cast at this
    linarith [(abs_le.1 both).1, mul_le_mul_of_nonneg_right lower K.cast_nonneg]
  · have : (-I * h) • Φ.p + (-I * h) • Φ.q = X := by
      simp only [Φ, smul_eq_C_mul, map_mul, map_neg]
      linear_combination X * halfC - 2 * C h * X * sqC
    have jet : polar _ K (Φ.p ^ (K - l) * X ^ l.1) = _ := polar_jet (.some I) l
    beta_reduce
    rw [Fin.val_zero, value, this, map_smul, LinearMap.smul_apply, jet, smul_smul e, inv, one_smul]

end PadeSections

end FontaineMazurTheory.Heights
