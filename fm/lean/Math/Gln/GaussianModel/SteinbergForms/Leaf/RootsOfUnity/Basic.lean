import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter
open scoped Topology
variable [SteinbergRankThree.Datum]

def pw (v : ℝ) : NNReal := (ℓ : NNReal)⁻¹ ^ v
@[simp] theorem negPower_pos (v : ℝ) : 0 < pw v := NNReal.rpow_pos (inv_pos.2 SteinbergRankThree.Half.ell_pos)
@[simp] theorem pw_ne_zero (v : ℝ) : pw v ≠ 0 := (negPower_pos v).ne'
@[simp] theorem negPower_zero : pw 0 = 1 := NNReal.rpow_zero _
theorem negPower_one : pw 1 = (ℓ : NNReal)⁻¹ := NNReal.rpow_one _
theorem pw_add (u v : ℝ) : pw (u + v) = pw u * pw v := NNReal.rpow_add (inv_pos.2 SteinbergRankThree.Half.ell_pos).ne' ..
theorem negPower_neg (v : ℝ) : pw (-v) = (pw v)⁻¹ := NNReal.rpow_neg ..
theorem negPower_rpow (u v : ℝ) : pw u ^ v = pw (u * v) := (NNReal.rpow_mul ..).symm
theorem negPower_pow (u : ℝ) (k : ℕ) : pw u ^ k = pw (u * k) := by rw [← negPower_rpow, NNReal.rpow_natCast]
theorem pw_strictAnti : StrictAnti pw := fun _ _ =>
  NNReal.rpow_lt_rpow_of_exponent_gt (inv_pos.2 SteinbergRankThree.Half.ell_pos) (inv_lt_one_of_one_lt₀ SteinbergRankThree.Half.one_lt_ell)
@[simp] theorem negPower_le_negPower {u v : ℝ} : pw u ≤ pw v ↔ v ≤ u := pw_strictAnti.le_iff_ge
@[simp] theorem powNeg_lt_powNeg_iff {u v : ℝ} : pw u < pw v ↔ v < u := pw_strictAnti.lt_iff_gt
@[simp] theorem negPower_le_one {v : ℝ} : pw v ≤ 1 ↔ 0 ≤ v := by rw [← negPower_zero, negPower_le_negPower]
@[simp] theorem powNeg_lt_one_iff {v : ℝ} : pw v < 1 ↔ 0 < v := by rw [← negPower_zero, powNeg_lt_powNeg_iff]
@[gcongr] theorem negPower_anti {u v : ℝ} (h : v ≤ u) : pw u ≤ pw v := negPower_le_negPower.2 h

theorem ell_gt : (1 : ℝ) < ℓ := SteinbergRankThree.Half.one_lt_ell
theorem ell_gt_zero : (0 : ℝ) < ℓ := SteinbergRankThree.Half.ell_pos
theorem ell_prime : (ℓ).Prime := Fact.out
@[simp] theorem ell_ne : ℓ ≠ 0 := ell_prime.ne_zero
theorem ell_inv_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ell_gt
theorem eventually_le_pow (a : ℝ) : ∀ᶠ k : ℕ in atTop, a ≤ (ℓ : ℝ) ^ k := (tendsto_pow_atTop_atTop_of_one_lt ell_gt).eventually_ge_atTop a

omit [SteinbergRankThree.Datum] in
theorem norm_add_le' {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} {r} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)
omit [SteinbergRankThree.Datum] in
theorem norm_sub_le' {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} {r} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le' h (by simpa)
omit [SteinbergRankThree.Datum] in
theorem norm_eq_of_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

class InC (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] where
  toC : K →ₐ[ℚ_[ℓ]] ℂ_[ℓ]
  norm_toC (x) : ‖toC x‖ = ‖x‖
  [ultra : IsUltrametricDist K]
  [closed : IsAlgClosed K]
  complete (x : K) : ∃ S : Subalgebra ℚ_[ℓ] K, x ∈ S ∧ IsComplete (S : Set K)
  dense : DenseRange toC
export InC (toC norm_toC)
attribute [simp] norm_toC
attribute [scoped instance 50] InC.ultra InC.closed

instance : InC Cl where
  toC := IsScalarTower.toAlgHom ..
  norm_toC := PadicComplex.norm_extends ℓ
  complete x :=
    have : Module.Finite ℚ_[ℓ] (Algebra.adjoin ℚ_[ℓ] {x}).toSubmodule := Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral x)
    ⟨_, Algebra.self_mem_adjoin_singleton _ x, Submodule.complete_of_finiteDimensional (Algebra.adjoin ℚ_[ℓ] {x}).toSubmodule⟩
  dense := UniformSpace.Completion.denseRange_coe

instance : InC ℂ_[ℓ] where
  toC := .id ..
  norm_toC _ := rfl
  complete _ := ⟨⊤, trivial, isComplete_univ⟩
  dense := denseRange_id

@[simp] theorem toC_self (x : ℂ_[ℓ]) : toC x = x := rfl
theorem toC_eq (x : Cl) : toC x = x := rfl

variable (K : Type) [NontriviallyNormedField K] in
structure Roots where
  char : AddChar ℚ_[ℓ] K
  cont : Continuous char

namespace Roots
variable {K : Type} [NontriviallyNormedField K] {x y : Roots K}

instance : FunLike (Roots K) ℚ_[ℓ] K := ⟨(·.char), by rintro ⟨x⟩ ⟨y⟩ h; congr; exact DFunLike.coe_injective h⟩
@[ext] theorem ext (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[fun_prop] protected theorem continuous (x : Roots K) : Continuous x := x.cont
@[simp] theorem apply_zero (x : Roots K) : x 0 = 1 := x.char.map_zero_eq_one
theorem apply_add (x : Roots K) (a b) : x (a + b) = x a * x b := x.char.map_add_eq_mul a b
theorem apply_neg (x : Roots K) (a) : x (-a) = (x a)⁻¹ := x.char.map_neg_eq_inv a
theorem apply_nat_mul (x : Roots K) (k : ℕ) (a) : x (k * a) = x a ^ k := by rw [← nsmul_eq_mul]; exact x.char.map_nsmul_eq_pow k a
@[simp] theorem apply_ne_zero (x : Roots K) (a) : x a ≠ 0 := (x.char.val_isUnit a).ne_zero

instance instZero : Zero (Roots K) := ⟨1, continuous_const⟩
instance instAdd : Add (Roots K) := ⟨fun x y => ⟨x.char * y.char, x.cont.mul y.cont⟩⟩
instance : SMul ℚ_[ℓ] (Roots K) := ⟨fun c x => ⟨x.char.mulShift c, x.cont.comp (continuous_const.mul continuous_id)⟩⟩
instance instNeg : Neg (Roots K) := ⟨((-1 : ℚ_[ℓ]) • ·)⟩
@[simp] theorem zero_apply (a) : (0 : Roots K) a = 1 := rfl
@[simp] theorem add_apply (x y : Roots K) (a) : (x + y) a = x a * y a := rfl
@[simp] theorem smul_apply (c : ℚ_[ℓ]) (x : Roots K) (a) : (c • x) a = x (c * a) := rfl
@[simp] theorem neg_apply (x : Roots K) (a) : (-x) a = (x a)⁻¹ := (smul_apply (-1) x a).trans (by simp [apply_neg])

instance instAddCommGroup : AddCommGroup (Roots K) where
  add_assoc _ _ _ := by ext; simp [mul_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [mul_comm]
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ_[ℓ] (Roots K) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc, mul_left_comm]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := by ext; simp [add_mul, apply_add]
  zero_smul _ := by ext; simp

@[simp] theorem sub_apply (x y : Roots K) (a) : (x - y) a = x a / y a := by simp [sub_eq_add_neg, div_eq_mul_inv]
@[simp] theorem sum_apply {ι} (s : Finset ι) (x : ι → Roots K) (a) : (∑ i ∈ s, x i) a = ∏ i ∈ s, x i a := by
  induction s using Finset.cons_induction <;> simp [*]

variable [NormedAlgebra ℚ_[ℓ] K] [InC K]


omit [InC K] in
theorem norm_ell : ‖(ℓ : K)‖ = (ℓ : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[ℓ] K), norm_algebraMap', Padic.norm_p]
omit [InC K] in
theorem cast_ell_ne : (ℓ : K) ≠ 0 := by rw [← norm_ne_zero_iff, norm_ell]; simp

omit [NormedAlgebra ℚ_[ℓ] K] [InC K] in
theorem tendsto_apply (x : Roots K) (a) : Tendsto (fun k : ℕ => ‖x (ℓ ^ k * a) - 1‖) atTop (𝓝 0) := by
  have := (x.continuous.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const a)
  simpa using tendsto_iff_norm_sub_tendsto_zero.1 this

@[simp] theorem norm_apply (x : Roots K) (a) : ‖x a‖ = 1 := by
  obtain ⟨k, h⟩ := ((x.tendsto_apply a).eventually_lt_const one_pos).exists
  have := norm_eq_of_lt (h.trans_eq (norm_one (α := K)).symm)
  rwa [← Nat.cast_pow, apply_nat_mul, norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by simp)] at this

theorem norm_sub_pow_le (x : Roots K) (a) : ‖x (ℓ * a) - 1 - (x a - 1) ^ ℓ‖ ≤ (ℓ : ℝ)⁻¹ * ‖x a - 1‖ := by
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq ell_prime (⟨x a - 1, show ‖x a - 1‖ ≤ 1 from norm_sub_le' (by simp) (by simp)⟩ : (NormedField.valuation (K := K)).integer) 1
  have : (x a - 1 + 1) ^ ℓ = (x a - 1) ^ ℓ + 1 ^ ℓ + ℓ * (x a - 1) * 1 * r := congrArg Subtype.val h
  rw [show x (ℓ * a) - 1 - (x a - 1) ^ ℓ = ℓ * (x a - 1) * r by rw [apply_nat_mul]; linear_combination this, norm_mul, norm_mul, norm_ell]
  exact mul_le_of_le_one_right (by positivity) r.2

theorem norm_apply_sub_one_lt (x : Roots K) (a) : ‖x a - 1‖ < 1 := by
  refine (norm_sub_le' (by simp) (by simp)).lt_of_ne fun e => ?_
  obtain ⟨k, h⟩ := ((x.tendsto_apply a).eventually_lt_const one_pos).exists
  apply h.ne; clear h
  induction k with
  | zero => simpa
  | succ k i => rw [pow_succ', mul_assoc, norm_eq_of_lt ((x.norm_sub_pow_le _).trans_lt _)] <;> simp [i, ell_inv_lt]

theorem norm_sub_smul_le (x : Roots K) (a) {c : ℚ_[ℓ]} (h : ‖c‖ ≤ 1) : ‖x (c * a) - 1 - c • (x a - 1)‖ ≤ ‖x a - 1‖ ^ 2 := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[ℓ] => ‖x (c * a) - 1 - (c : ℚ_[ℓ]) • (x a - 1)‖ ≤ ‖x a - 1‖ ^ 2) ⟨c, h⟩
    (isClosed_le (by have : Continuous fun c : ℤ_[ℓ] => (c : ℚ_[ℓ]) := continuous_subtype_val; fun_prop) continuous_const) fun k => ?_
  simp only [PadicInt.coe_natCast, apply_nat_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  induction k with
  | zero => simp
  | succ k i =>
    rw [show x a ^ (k + 1) - 1 - ↑(k + 1) * (x a - 1) = x a * (x a ^ k - 1 - k * (x a - 1)) + k * (x a - 1) ^ 2 by push_cast; ring]
    exact norm_add_le' (by simpa) (by grw [norm_mul, IsUltrametricDist.norm_natCast_le_one]; simp)

theorem norm_mono (x : Roots K) {a b} (h : ‖a‖ ≤ ‖b‖) : ‖x a - 1‖ ≤ ‖x b - 1‖ := by
  obtain rfl | n := eq_or_ne b 0; · simp_all
  have l : ‖a / b‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  simpa [n] using norm_add_le' ((x.norm_sub_smul_le b l).trans (pow_le_of_le_one (norm_nonneg _) (x.norm_apply_sub_one_lt b).le two_ne_zero))
    ((norm_smul (a / b) (x b - 1)).trans_le (mul_le_of_le_one_left (norm_nonneg _) l))

theorem norm_step {a} (h : (ℓ : ℝ)⁻¹ ≤ ‖x (ℓ * a) - 1‖ ∨ (ℓ : ℝ)⁻¹ ≤ ‖x a - 1‖ ^ ℓ) : ‖x (ℓ * a) - 1‖ = ‖x a - 1‖ ^ ℓ := by
  have := (x.norm_sub_pow_le a).trans_lt (mul_lt_of_lt_one_right (inv_pos.2 ell_gt_zero) (x.norm_apply_sub_one_lt a))
  rw [← norm_pow] at h ⊢
  obtain h | h := h; exacts [(norm_eq_of_lt ((norm_sub_rev ..).trans_lt (this.trans_le h))).symm, norm_eq_of_lt (this.trans_le h)]

theorem norm_steps {a} (k : ℕ) (h : (ℓ : ℝ)⁻¹ ≤ ‖x (ℓ ^ k * a) - 1‖ ∨ (ℓ : ℝ)⁻¹ ≤ ‖x a - 1‖ ^ ℓ ^ k) : ‖x (ℓ ^ k * a) - 1‖ = ‖x a - 1‖ ^ ℓ ^ k := by
  induction k with
  | zero => simp
  | succ k i =>
    rw [pow_succ', mul_assoc, pow_succ, pow_mul] at h ⊢
    obtain h | h := h
    · have e := norm_step (.inl h)
      rw [e, i (.inl ((e ▸ h).trans (pow_le_of_le_one (norm_nonneg _) (x.norm_apply_sub_one_lt _).le ell_ne)))]
    · have e := i (.inr (h.trans (pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) (x.norm_apply_sub_one_lt _).le) ell_ne)))
      rw [← e] at h ⊢
      exact norm_step (.inr h)

theorem norm_apply_mul_le (x : Roots K) {a} (h : ‖x a - 1‖ ≤ (ℓ : ℝ)⁻¹) (k : ℕ) : ‖x (ℓ ^ k * a) - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ k * ‖x a - 1‖ := by
  induction k with
  | zero => simp
  | succ k i =>
    have l := i.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) ell_inv_lt.le)) |>.trans h
    grw [pow_succ', mul_assoc, pow_succ', mul_assoc, ← i]
    simpa using norm_add_le' (r := (ℓ : ℝ)⁻¹ * ‖x (ℓ ^ k * a) - 1‖) (b := (ℓ : ℚ_[ℓ]) • (x (ℓ ^ k * a) - 1))
      ((x.norm_sub_smul_le (ℓ ^ k * a) Padic.norm_p_lt_one.le).trans (by rw [sq]; gcongr)) (by simp [norm_smul])

theorem exists_abs (x : Roots K) : ∃ r, ∀ᶠ k : ℕ in atTop, ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ^ ℓ ^ k = r := by
  by_cases! h : ∀ a, ‖x a - 1‖ ≤ (ℓ : ℝ)⁻¹
  · have this (a) : ‖x a - 1‖ ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ell_inv_lt) fun k => by
      simpa using (x.norm_apply_mul_le (h ((ℓ ^ k : ℚ_[ℓ])⁻¹ * a)) k).trans (mul_le_of_le_one_right (by positivity) (x.norm_apply_sub_one_lt _).le)
    exact ⟨0, .of_forall fun k => by simp [norm_le_zero_iff.1 (this _)]⟩
  obtain ⟨a, h⟩ := h
  obtain ⟨j, l⟩ := (eventually_le_pow ‖a‖).exists
  refine ⟨‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ j) - 1‖ ^ ℓ ^ j, eventually_atTop.2 ⟨j, fun k m => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' m
  rw [pow_add ℓ, pow_mul, ← norm_steps k (.inl (h.le.trans (x.norm_mono (by simpa [pow_add]))))]; simp [pow_add]

private def abs (x : Roots K) : ℝ := x.exists_abs.choose
private theorem abs_spec (x : Roots K) : ∀ᶠ k : ℕ in atTop, ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ^ ℓ ^ k = x.abs := x.exists_abs.choose_spec
private theorem abs_nonneg (x : Roots K) : 0 ≤ x.abs := by obtain ⟨k, h⟩ := x.abs_spec.exists; rw [← h]; positivity
private theorem abs_add (x y : Roots K) : (x + y).abs ≤ max x.abs y.abs := by
  obtain ⟨k, a, b, c⟩ := (x.abs_spec.and (y.abs_spec.and (x + y).abs_spec)).exists
  have this (a) : ‖(x + y) a - 1‖ ≤ max ‖x a - 1‖ ‖y a - 1‖ := by
    rw [show (x + y) a - 1 = x a - 1 + x a * (y a - 1) by simp; ring]; exact norm_add_le' (by simp) (by simp)
  rw [← a, ← b, ← c, le_max_iff]; refine (le_max_iff.1 (this ((ℓ : ℚ_[ℓ])⁻¹ ^ k))).imp ?_ ?_ <;> intro h <;> gcongr

instance : NormedAddCommGroup (Roots K) := AddGroupNorm.toNormedAddCommGroup
  { toFun := abs
    map_zero' := by obtain ⟨k, h⟩ := (0 : Roots K).abs_spec.exists; simp [← h]
    add_le' x y := (abs_add x y).trans (max_le_add_of_nonneg x.abs_nonneg y.abs_nonneg)
    neg' x := by
      obtain ⟨k, a, b⟩ := (x.abs_spec.and (-x).abs_spec).exists
      rw [← a, ← b, neg_apply, ← apply_neg]; congr 1; exact (x.norm_mono (by simp)).antisymm (x.norm_mono (by simp))
    eq_zero_of_map_eq_zero' x h := ext fun a => by
      obtain ⟨k, e, l⟩ := (x.abs_spec.and (eventually_le_pow ‖a‖)).exists
      rw [← sub_eq_zero, ← norm_le_zero_iff, ← eq_zero_of_pow_eq_zero (e.trans h)]; exact x.norm_mono (by simpa) }
instance : IsUltrametricDist (Roots K) := .isUltrametricDist_of_forall_norm_add_le_max_norm abs_add

theorem eventually_norm (x : Roots K) : ∀ᶠ k : ℕ in atTop, ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ^ ℓ ^ k = ‖x‖ := x.abs_spec
theorem norm_lt_one (x : Roots K) : ‖x‖ < 1 := by
  obtain ⟨k, h⟩ := x.eventually_norm.exists; exact h ▸ pow_lt_one₀ (norm_nonneg _) (x.norm_apply_sub_one_lt _) (by simp)

theorem exists_norm (x : Roots K) : ∃ C, ∀ a, C ≤ ‖a‖ → ‖x a - 1‖ ^ ‖a‖ = ‖x‖ := by
  obtain ⟨j, h⟩ := eventually_atTop.1 x.eventually_norm
  refine ⟨ℓ ^ j, fun a l => ?_⟩
  have e := Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.1 ((pow_pos ell_gt_zero j).trans_le l))
  rw [e, ← zpow_natCast, zpow_le_zpow_iff_right₀ ell_gt] at l
  obtain ⟨k, v⟩ := Int.eq_ofNat_of_zero_le (a := -a.valuation) (by omega)
  rw [v, zpow_natCast] at e
  rw [← h k (by omega), e, ← Nat.cast_pow, Real.rpow_natCast]; congr 1; exact (x.norm_mono (by simp [e])).antisymm (x.norm_mono (by simp [e]))

protected theorem norm_smul {c : ℚ_[ℓ]} (h : c ≠ 0) (x : Roots K) : ‖c • x‖ = ‖x‖ ^ ‖c‖⁻¹ := by
  obtain ⟨⟨C, k⟩, D, l⟩ := And.intro x.exists_norm (c • x).exists_norm
  obtain ⟨a, m⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (max (C / ‖c‖) D)
  rw [max_lt_iff, div_lt_iff₀' (by simpa), ← norm_mul] at m
  rw [← l a m.2.le, ← k _ m.1.le, ← Real.rpow_mul (norm_nonneg _), smul_apply, norm_mul]; congr 1; field_simp

theorem norm_eq (h : (ℓ : ℝ)⁻¹ ≤ ‖x 1 - 1‖ ∨ (ℓ : ℝ)⁻¹ ≤ ‖x‖) : ‖x 1 - 1‖ = ‖x‖ := by
  obtain ⟨k, e⟩ := x.eventually_norm.exists
  have := norm_steps (x := x) (a := (ℓ : ℚ_[ℓ])⁻¹ ^ k) k
  rw [e, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow] at this; exact this h
theorem max_norm (x : Roots K) : max ‖x 1 - 1‖ (ℓ : ℝ)⁻¹ = max ‖x‖ (ℓ : ℝ)⁻¹ := by have := norm_eq (x := x); grind

theorem tendsto_zero_iff {ι} {l : Filter ι} {x : ι → Roots K} : Tendsto x l (𝓝 0) ↔ ∀ k : ℕ, ∀ᶠ i in l, ‖x i ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ (ℓ : ℝ)⁻¹ := by
  have (x : Roots K) (k : ℕ) : ‖x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) - 1‖ ≤ (ℓ : ℝ)⁻¹ ↔ ‖x‖ ≤ (ℓ : ℝ)⁻¹ ^ ℓ ^ k := by
    rw [← max_eq_right_iff, ← mul_one (_ ^ k), ← smul_apply, max_norm, max_eq_right_iff, Roots.norm_smul (by simp),
      Real.rpow_inv_le_iff_of_pos (norm_nonneg _) (by positivity) (norm_pos_iff.2 (by simp)), ← Real.rpow_natCast _ (ℓ ^ k)]; simp
  simp only [this, NormedAddGroup.tendsto_nhds_zero]
  refine ⟨fun h k => (h _ (pow_pos (inv_pos.2 ell_gt_zero) _)).mono fun _ => le_of_lt, fun h ε p => ?_⟩
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one p ell_inv_lt
  exact (h k).mono fun _ h => (h.trans (pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (Nat.lt_pow_self ell_prime.one_lt).le)).trans_lt e

theorem norm_sub_apply (x y : Roots K) (a) : ‖(x - y) a - 1‖ = ‖x a - y a‖ := by simp [div_sub_one]

theorem tendsto_of_apply {ι} {l : Filter ι} {x : ι → Roots K} (h : ∀ k : ℕ, Tendsto (x · ((ℓ : ℚ_[ℓ])⁻¹ ^ k)) l (𝓝 (y ((ℓ : ℚ_[ℓ])⁻¹ ^ k)))) : Tendsto x l (𝓝 y) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff]; simp only [norm_sub_apply]
  exact fun k => (tendsto_iff_norm_sub_tendsto_zero.1 (h k)).eventually_le_const (inv_pos.2 ell_gt_zero)

theorem uniformContinuous_apply (a) : UniformContinuous fun x : Roots K => x a := Metric.uniformContinuous_iff.2 fun ε p => by
  obtain ⟨j, e⟩ := exists_pow_lt_of_lt_one p ell_inv_lt
  obtain ⟨k, l⟩ := (eventually_le_pow ‖a‖).exists
  obtain ⟨δ, q, h⟩ := Metric.eventually_nhds_iff.1 (tendsto_zero_iff.1 (tendsto_id (x := 𝓝 (0 : Roots K))) (j + k))
  refine ⟨δ, q, fun x y d => lt_of_le_of_lt ?_ e⟩
  rw [dist_eq_norm] at d ⊢; rw [← norm_sub_apply]
  exact (norm_mono _ (by simpa [pow_add])).trans <| ((x - y).norm_apply_mul_le (h (by simpa)) j).trans (mul_le_of_le_one_right (by positivity) (norm_apply_sub_one_lt ..).le)

@[fun_prop] theorem continuous_smul (x : Roots K) : Continuous fun c : ℚ_[ℓ] => c • x :=
  continuous_iff_continuousAt.2 fun c => tendsto_of_apply fun _ => (x.continuous.comp (continuous_id.mul continuous_const)).tendsto c

def size (x : Roots K) : ℝ := -(1 - (ℓ : ℝ)⁻¹) * Real.logb ℓ ‖x‖
@[simp] theorem size_zero : (0 : Roots K).size = 0 := by simp [size]
theorem size_pos (h : x ≠ 0) : 0 < x.size := mul_pos_of_neg_of_neg (by simpa using ell_inv_lt) (Real.logb_neg ell_gt (by simpa) x.norm_lt_one)
theorem size_smul (c : ℚ_[ℓ]) (x : Roots K) : (c • x).size = ‖c‖⁻¹ * x.size := by
  obtain rfl | h := eq_or_ne c 0; · simp
  obtain rfl | k := eq_or_ne x 0; · simp
  rw [size, size, Roots.norm_smul h, Real.logb_rpow_eq_mul_logb_of_pos (by simpa)]; ring
theorem nnnorm_eq (h : x ≠ 0) : ‖x‖₊ = pw (x.size * ℓ / (ℓ - 1)) := by
  have := sub_ne_zero.2 ell_gt.ne'; have := ell_gt_zero
  rw [show x.size * ℓ / (ℓ - 1) = -Real.logb ℓ ‖x‖ by rw [size]; field_simp]
  ext; simp [pw, Real.inv_rpow, Real.rpow_neg, Real.rpow_logb this ell_gt.ne' (norm_pos_iff.2 h)]
theorem size_le_size (h : x ≠ 0) (k : y ≠ 0) : x.size ≤ y.size ↔ ‖y‖ ≤ ‖x‖ := by
  rw [size, size, mul_le_mul_left_of_neg (by simpa using ell_inv_lt), Real.logb_le_logb ell_gt (by simpa) (by simpa)]

theorem exists_char {c : K} (h : ‖c - 1‖ < 1) : ∃ χ : AddChar ℤ_[ℓ] K, Continuous χ ∧ χ 1 = c := by
  obtain ⟨S, m, k⟩ := InC.complete (c - 1)
  have : CompleteSpace S := k.completeSpace_coe
  let : Algebra ℤ_[ℓ] S := ((algebraMap ℚ_[ℓ] S).comp PadicInt.Coe.ringHom).toAlgebra
  have : @IsBoundedSMul ℤ_[ℓ] S _ _ _ _ this.toSMul := @IsBoundedSMul.of_norm_smul_le ℤ_[ℓ] S _ _ this.toModule fun a b =>
    show ‖algebraMap ℚ_[ℓ] K a * b‖ ≤ ‖a‖ * ‖b.1‖ by simp
  have t : Tendsto (fun k : ℕ => (⟨_, m⟩ : S) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  exact ⟨S.val.toMonoidHom.compAddChar (PadicInt.addChar_of_value_at_one _ t), continuous_subtype_val.comp (PadicInt.continuous_addChar_of_value_at_one t), by simp⟩

theorem exists_of_seq {c : ℕ → K} (h : ∀ k, ‖c k - 1‖ < 1) (e : ∀ k, c (k + 1) ^ ℓ = c k) : ∃ x : Roots K, ∀ k, x ((ℓ : ℚ_[ℓ])⁻¹ ^ k) = c k := by
  choose χ k o using fun k => exists_char (h k)
  have s (j) : ∀ a, χ (j + 1) (ℓ * a) = χ j a := congrFun <| PadicInt.denseRange_natCast.equalizer ((k _).comp (continuous_const.mul continuous_id)) (k j) <| by
    ext i; have (j) (i : ℕ) : χ j i = c j ^ i := by rw [← o, ← AddChar.map_nsmul_eq_pow, nsmul_one]
    change χ _ (ℓ * i) = χ _ i; rw [← Nat.cast_mul, this, this, pow_mul, e]
  have u {i j} {a b : ℤ_[ℓ]} {v : ℚ_[ℓ]} (p : a = ℓ ^ i * v) (q : b = ℓ ^ j * v) : χ i a = χ j b := by
    wlog l : i ≤ j; · exact (this h e χ k o s q p (by omega)).symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    obtain rfl : b = ℓ ^ j * a := PadicInt.ext (by push_cast [p, q]; ring)
    clear q l; induction j with
    | zero => simp
    | succ j r => rw [r, pow_succ', mul_assoc, ← add_assoc, s]
  have v (a : ℚ_[ℓ]) : ∀ᶠ j : ℕ in atTop, ∃ b : ℤ_[ℓ], b = ℓ ^ j * a :=
    (eventually_le_pow ‖a‖).mono fun j l => ⟨⟨ℓ ^ j * a, by grw [norm_mul, l]; simp⟩, rfl⟩
  choose j b p using fun a => (v a).exists
  let x : AddChar ℚ_[ℓ] K := ⟨fun a => χ (j a) (b a), (u (j := 0) (b := 0) (p 0) (by simp)).trans (by simp), fun a a' => by
    obtain ⟨i, ⟨d, q⟩, d', r⟩ := ((v a).and (v a')).exists
    rw [u (p a) q, u (p a') r, ← AddChar.map_add_eq_mul]; exact u (p _) (by simp [q, r, mul_add])⟩
  have z : ContinuousAt x 0 := (PadicInt.isOpenEmbedding_coe (p := ℓ) |>.continuousAt_iff (x := (0 : ℤ_[ℓ]))).1 <|
    ((k 0).congr fun a => u (by simp) (p a)).continuousAt
  refine ⟨⟨x, continuous_iff_continuousAt.2 fun a => ?_⟩, fun i => (u (p _) (by simp)).trans (o i)⟩
  refine ((z.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self a)).mul (continuousAt_const (y := x a))).congr (.of_forall fun d => ?_)
  simp [← AddChar.map_add_eq_mul]

theorem norm_root_lt {d : K} (l : ‖d ^ ℓ - 1‖ < 1) : ‖d - 1‖ < 1 := by
  have n : ‖d‖ = 1 := by rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) ell_ne, ← norm_pow, norm_eq_of_lt (b := 1) (by simpa using l), norm_one]
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq ell_prime (⟨d - 1, show ‖d - 1‖ ≤ 1 from norm_sub_le' n.le (by simp)⟩ : (NormedField.valuation (K := K)).integer) 1
  have : (d - 1 + 1) ^ ℓ = (d - 1) ^ ℓ + 1 ^ ℓ + ℓ * (d - 1) * 1 * r := congrArg Subtype.val h
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) ell_ne, ← norm_pow, show (d - 1) ^ ℓ = d ^ ℓ - 1 + ℓ * (1 - d) * r by linear_combination -this]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt l ?_)
  grw [norm_mul, norm_mul, show ‖r.1‖ ≤ 1 from r.2, norm_sub_le' norm_one.le n.le]; simp [norm_ell, ell_inv_lt]

theorem exists_apply_one {c : K} (h : ‖c - 1‖ < 1) : ∃ x : Roots K, x 1 = c := by
  have (c : {c : K // ‖c - 1‖ < 1}) : ∃ d : {c : K // ‖c - 1‖ < 1}, d.1 ^ ℓ = c :=
    let ⟨d, e⟩ := IsAlgClosed.exists_pow_nat_eq c.1 ell_prime.pos; ⟨⟨d, norm_root_lt (e ▸ c.2)⟩, e⟩
  choose f e using this
  obtain ⟨x, k⟩ := exists_of_seq (c := fun k => (f^[k] ⟨c, h⟩).1) (fun _ => Subtype.prop (p := fun c : K => ‖c - 1‖ < 1) _) fun k => by rw [Function.iterate_succ_apply', e]
  exact ⟨x, by simpa using k 0⟩

instance : CompleteSpace (Roots ℂ_[ℓ]) := Metric.complete_of_cauchySeq_tendsto fun x h => by
  choose c t using fun k : ℕ => cauchySeq_tendsto_of_complete ((uniformContinuous_apply ((ℓ : ℚ_[ℓ])⁻¹ ^ k)).comp_cauchySeq h)
  obtain ⟨y, e⟩ := exists_of_seq (c := c) (fun k => mem_ball_iff_norm.1 <| (IsUltrametricDist.isClosed_ball _ _).mem_of_tendsto (t k) <|
    .of_forall fun i => mem_ball_iff_norm.2 (norm_apply_sub_one_lt ..)) fun k => tendsto_nhds_unique ((t (k + 1)).pow ℓ) <| (t k).congr fun i => by
      simp only [Function.comp, ← apply_nat_mul]; rw [pow_succ', mul_inv_cancel_left₀ (by simp)]
  exact ⟨y, tendsto_of_apply fun k => e k ▸ t k⟩

end Roots
end SteinbergForms.Leaf
