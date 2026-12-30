import Gln.GaussianModel.MaassForms.Adelic.Operators.Unfolding
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.Horocycle

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic Operators
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {f : Edges ℓ → ℝ} {C : ℝ}

variable (ℓ) in
def triangular (n t : ℤ) : SL(2, ℚ) := ⟨!![ℓ ^ n, t / ℓ; 0, ((ℓ : ℚ) ^ n)⁻¹], by simp [zpow_ne_zero, NeZero.ne]⟩

@[simp] theorem coe_triangular (n t) : (triangular ℓ n t).1 = !![(ℓ : ℚ) ^ n, t / ℓ; 0, ((ℓ : ℚ) ^ n)⁻¹] := rfl

def depth : Bool → Option (Fin ℓ) → ℤ
  | true, i => if i = none then -1 else 0
  | false, i => if i = some 0 then 0 else 1

theorem exists_triangular_spoke (h : ¬ℓ ∣ M) (odd i) :
    ∃ t : ℤ, slToRationalGL ((triangular ℓ (depth odd i) (M * t))⁻¹ * adjacentEdgeMatrix ℓ odd i) ∈ stab ℓ (!odd).toInt := by
  have z : (M : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 h
  have n := NeZero.ne (ℓ : ℚ)
  have k {γ : SL(2, ℚ)} {n : ℤ} (a b c d : ℤ) (e : γ.1 = !![(a : ℚ), b / ℓ ^ n; c * ℓ ^ n, d]) : slToRationalGL γ ∈ stab ℓ n := by
    have z : (ℓ ^ n : ℚ_[ℓ]) ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e, mul_div_cancel₀ _ z, z, Padic.norm_int_le_one, -norm_mul, -norm_div]
  rcases odd, i with ⟨_ | _, _ | j⟩
  · exact ⟨0, k 0 (-1) 1 0 (by simp [depth, adjacentEdgeMatrix, neg_div])⟩
  · obtain rfl | e := eq_or_ne j 0
    · exact ⟨0, k 1 0 0 1 (by simp [depth, adjacentEdgeMatrix])⟩
    have y : (j.1 : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt (Fin.pos_iff_ne_zero.2 e) j.2)
    obtain ⟨t, a⟩ := ZMod.intCast_surjective (M * j.1 : ZMod ℓ)⁻¹
    obtain ⟨s, b⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (M * t * j.1) 1 ℓ).1 (by push_cast [a]; field_simp)
    qify at b
    exact ⟨t, k s (-(M * t)) j.1 ℓ (by simp [depth, adjacentEdgeMatrix, e, neg_div]; field_simp; simp; linarith)⟩
  · exact ⟨0, k 0 (-1) 1 0 (by simp [depth, adjacentEdgeMatrix, neg_div, n])⟩
  · obtain ⟨t, a⟩ := ZMod.intCast_surjective (j.1 / M : ZMod ℓ)
    obtain ⟨s, b⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (M * t) j.1 ℓ).1 (by push_cast [a]; field_simp)
    qify at b
    exact ⟨t, k 1 s 0 1 (by simp [depth, adjacentEdgeMatrix]; field_simp; linarith)⟩

theorem fin_triangular_mem (n t : ℤ) : fin ((triangular ℓ n (M * t)).map (algebraMap ℚ (Af ℓ))) ∈ U ℓ M := by
  have k (p : Away ℓ) : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes p.2.1 Fact.out).2 p.2.2)
  refine mem_level.2 ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;> intro p <;> simp [k]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

def Decays (M : ℕ) (f : Edges ℓ → ℝ) (C : ℝ) : Prop :=
  ∀ u ∈ U ℓ M, ∀ r, CoeffLe (fun x => f (u * real (r * upper x) : G ℓ)) (C * size r ^ (-1 / 20 : ℝ))

theorem Decays.triangular (h : Decays M f C) (n t : ℤ) {u} (m : u ∈ U ℓ M) (r) :
    CoeffLe (fun x => f (u * real (r * upper x) * rat (slToRationalGL (triangular ℓ n (M * t))) : G ℓ))
      (((ℓ : ℝ) ^ (-1 / 20 : ℝ)) ^ n * C * size r ^ (-1 / 20 : ℝ)) := by
  have p : (0 : ℝ) < ℓ ^ n := by have := NeZero.pos ℓ; positivity
  let b := (Gap.triangular ℓ n (M * t)).map (algebraMap ℚ ℝ)
  convert (h _ (mul_mem m (fin_triangular_mem n t)) (r * b)).affine (a := (((ℓ : ℝ) ^ n) ^ 2)⁻¹) (by positivity) 0 using 1
  · ext x
    have e : b * upper ((((ℓ : ℝ) ^ n) ^ 2)⁻¹ * x + 0) = upper x * b := by
      ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [b]; field_simp; ring
    rw [mul_assoc r, e, mul_assoc u (fin _), ← (commute_real_fin _ _).eq, rat_slToRationalGL]; simp only [map_mul, mul_assoc, b]
  · have e : size (r * b) = size r * ℓ ^ n := by simp [size, b, Matrix.mul_apply, max_mul_of_nonneg _ _ p.le]
    rw [e, Real.mul_rpow (size_pos r).le p.le, Real.rpow_zpow_comm ℓ.cast_nonneg]; ring

variable (ℓ) in
def rate (odd : Bool) : ℝ := (ℓ + 1 : ℝ)⁻¹ * ∑ i : Option (Fin ℓ), ((ℓ : ℝ) ^ (-1 / 20 : ℝ)) ^ depth odd i

theorem rate_pos (odd) : 0 < rate ℓ odd := by have := NeZero.pos ℓ; unfold rate; positivity

theorem rate_lt_one : rate ℓ false * rate ℓ true < 1 := by
  have l : (1 : ℝ) < ℓ := mod_cast Nat.Prime.one_lt Fact.out
  have a := Real.rpow_lt_one_of_one_lt_of_neg l (z := -1 / 20) (by norm_num)
  have b := Real.one_lt_rpow l (z := -1 / 20 + 2) (by norm_num)
  have p : (0 : ℝ) < ℓ ^ (-1 / 20 : ℝ) := by positivity
  have k (j : Option (Fin ℓ)) (s : ℝ) (m n : ℤ) : ∑ i, s ^ (if i = j then m else n) = s ^ m + ℓ * s ^ n := by
    simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', -Fintype.sum_option]
  rw [Real.rpow_add (by positivity), Real.rpow_two] at b
  simp only [rate, depth, k, zpow_zero, zpow_one, zpow_neg]
  generalize (ℓ : ℝ) ^ (-1 / 20 : ℝ) = s at *
  field_simp; nlinarith [mul_pos (sub_pos.2 a) (sub_pos.2 b)]

def step (odd : Bool) (f : Edges ℓ → ℝ) (x : Edges ℓ) : ℝ := (ℓ + 1 : ℝ)⁻¹ * around odd f x.out

theorem step_mk (odd f) (g : G ℓ) : step odd f (g : Edges ℓ) = (ℓ + 1 : ℝ)⁻¹ * around odd f g := by
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul (Γe ℓ) g
  rw [step, e, around_mul _ _ (Γe_le odd γ.2)]

theorem Decays.step (h : Decays M f C) (d : ¬ℓ ∣ M) {odd : Bool} (v : ∀ γ ∈ Γv ℓ (!odd).toInt, ∀ g : G ℓ, f ↑(g * γ) = f g) :
    Decays M (step odd f) (rate ℓ odd * C) := fun u m r => by
  choose t k using exists_triangular_spoke d odd
  convert (CoeffLe.sum fun i => h.triangular (depth odd i) (t i) m r).mul ((ℓ + 1 : ℝ)⁻¹ : ℝ) using 1
  · ext x; rw [step_mk, around, Complex.ofReal_mul, Complex.ofReal_sum]
    congr! 3 with i
    conv_rhs => rw [← v _ ⟨_, k i, rfl⟩]
    simp [mul_assoc]
  · rw [Complex.norm_of_nonneg (by positivity), rate, ← Finset.sum_mul, ← Finset.sum_mul]; ring

end Maass.Automorphic.Gap
