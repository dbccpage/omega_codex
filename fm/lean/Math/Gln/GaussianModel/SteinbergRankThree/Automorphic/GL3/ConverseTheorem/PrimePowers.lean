import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real
open Weights.Field (resDegree resDegree_pos)

variable {k : Type} [Field k] [NumberField k]

theorem prime_below (v : Place k) : (below v).Prime := Weights.Field.below_prime v

theorem placeNorm_eq_pow (v : Place k) : ResidueFieldSize v = below v ^ resDegree v := Weights.Field.placeNorm_eq_below_pow v

theorem two_le_placeNorm₃ (v : Place k) : 2 ≤ ResidueFieldSize v := Weights.Field.two_le_norm_place v

theorem placeNorm_pos₈ (v : Place k) : (0 : ℝ) < ResidueFieldSize v := mod_cast two_pos.trans_le (two_le_placeNorm₃ v)

theorem norm_le_primePower_size (n : Power k) : ResidueFieldSize n.1 ≤ size n := Nat.le_self_pow n.2.ne_zero _

theorem two_le_size (n : Power k) : 2 ≤ size n := (two_le_placeNorm₃ _).trans (norm_le_primePower_size n)

theorem size_pos (n : Power k) : (0 : ℝ) < size n := mod_cast two_pos.trans_le (two_le_size n)

@[simp] theorem exp_deg (n : Power k) : exp (deg n) = size n := exp_log (size_pos n)

theorem deg_eq (n : Power k) : deg n = (n.2 : ℕ) * log (ResidueFieldSize n.1) := by simp [deg, size]

theorem log_two_le_deg (n : Power k) : log 2 ≤ deg n := log_le_log two_pos (mod_cast two_le_size n)

theorem deg_pos (n : Power k) : 0 < deg n := (log_pos one_lt_two).trans_le (log_two_le_deg n)

theorem size_rpow (n : Power k) (s : ℝ) : (size n : ℝ) ^ s = exp (s * deg n) := by
  rw [rpow_def_of_pos (size_pos n), mul_comm, deg]

theorem size_cpow (n : Power k) (s : ℂ) : (size n : ℂ) ^ s = Complex.exp (s * deg n) := by
  rw [Complex.cpow_def_of_ne_zero (mod_cast (size_pos n).ne'), mul_comm, deg, Complex.natCast_log]

theorem norm_shift (M : Power k → ℂ) (s : ℂ) (n : Power k) : ‖shift M s n‖ = ‖M n‖ * exp (-s.re * deg n) := by
  simp [shift, Complex.norm_exp]

theorem shift_shift (M : Power k → ℂ) (s t : ℂ) : shift (shift M s) t = shift M (s + t) := by
  ext n; simp only [shift, mul_assoc, ← Complex.exp_add]; ring_nf

@[simp] theorem shift_zero (M : Power k → ℂ) : shift M 0 = M := by ext; simp [shift]

@[simp] theorem monomialDegree_single (n : Power k) (i : ℕ) : monomialDegree (Finsupp.single n i) = i * deg n := by
  simp [monomialDegree, Finsupp.weight_single]

theorem monomialDegree_nonneg (m : Power k →₀ ℕ) : 0 ≤ monomialDegree m := by
  rw [monomialDegree, Finsupp.weight_apply]; exact Finset.sum_nonneg fun n _ => nsmul_nonneg (deg_pos n).le _

theorem below_eq_minFac (n : Power k) : below n.1 = (size n).minFac := (Nat.pow_minFac n.2.ne_zero).symm

theorem eq_of_size_eq {n n' : Power k} (h : n.1 = n'.1) (e : size n = size n') : n = n' :=
  Prod.ext h (PNat.eq (Nat.pow_right_injective (two_le_placeNorm₃ n.1) (by simpa only [size, h] using e)))

variable (k) in
theorem finite_deg_le (x : ℝ) : {n : Power k | deg n ≤ x}.Finite := by
  refine ((Weights.Field.finite_placeNorm_le₂ k ⌊exp x⌋₊).prod
    ((Set.finite_Iic ⌊exp x⌋₊).preimage PNat.coe_injective.injOn)).subset fun n hn => ?_
  have : size n ≤ ⌊exp x⌋₊ := Nat.le_floor (exp_deg n ▸ exp_le_exp.2 hn)
  exact ⟨(norm_le_primePower_size n).trans this, (Nat.lt_pow_self (two_le_placeNorm₃ n.1)).le.trans this⟩

variable (k) in
def upTo (x : ℝ) : Finset (Power k) := (finite_deg_le k x).toFinset

@[simp] theorem mem_upTo {x : ℝ} {n : Power k} : n ∈ upTo k x ↔ deg n ≤ x := Set.Finite.mem_toFinset _

@[simp] theorem placeNorm_conj (v : Place k) : ResidueFieldSize (bar v) = ResidueFieldSize v := by
  unfold bar; split_ifs with h; exacts [h.choose_spec.2, rfl]

@[simp] theorem below_bar (v : Place k) : below (bar v) = below v := by simp [below]

@[simp] theorem size_conjPower (n : Power k) : size (conjPower n) = size n := by simp [size, conjPower]

@[simp] theorem deg_conjPower (n : Power k) : deg (conjPower n) = deg n := by simp [deg]

@[simp] theorem conjPower_fst (n : Power k) : (conjPower n).1 = bar n.1 := rfl

@[simp] theorem conjPower_snd (n : Power k) : (conjPower n).2 = n.2 := rfl

variable [IsImaginaryQuadratic k]

theorem card_le_two {p : ℕ} {s : Finset (Place k)} (h : ∀ v ∈ s, below v = p) : s.card ≤ 2 :=
  IsImaginaryQuadratic.degree (k := k) ▸ Weights.Field.card_le_finrank h

theorem bar_eq {v w : Place k} (ne : w ≠ v) (e : ResidueFieldSize w = ResidueFieldSize v) : bar v = w := by
  classical
  have h : ∃ w : Place k, w ≠ v ∧ ResidueFieldSize w = ResidueFieldSize v := ⟨w, ne, e⟩
  have ne' : bar v ≠ v := by simpa only [bar, h, ↓reduceDIte] using h.choose_spec.1
  by_contra n
  have := card_le_two (p := below v) (s := {bar v, w, v}) (by simp [below, e])
  rw [Finset.card_eq_three.2 ⟨_, _, _, n, ne', ne, rfl⟩] at this
  omega

@[simp] theorem bar_bar (v : Place k) : bar (bar v) = v := by
  by_cases h : bar v = v
  · rw [h, h]
  · exact bar_eq (Ne.symm h) (by simp)

@[simp] theorem conjPower_conjPower (n : Power k) : conjPower (conjPower n) = n := by simp [conjPower]

theorem conjPower_involutive : Function.Involutive (conjPower (k := k)) := conjPower_conjPower

theorem norm_le_below_sq (v : Place k) : ResidueFieldSize v ≤ below v ^ 2 := by
  have := Ideal.absNorm_dvd_norm_of_mem (Weights.Field.below_mem v)
  rw [← map_natCast (algebraMap ℤ (NumberField.RingOfIntegers k)), Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, IsImaginaryQuadratic.degree] at this
  exact Nat.le_of_dvd (pow_pos (prime_below v).pos 2) (by exact_mod_cast this)

theorem sum_size_le (s : Finset (Power k)) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ n ∈ s, f (size n) ≤ 2 * ∑ m ∈ s.image size, f m := by
  classical
  rw [Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf m)
  norm_cast
  rw [← Finset.card_image_of_injOn (f := Prod.fst) fun a ha b hb e => eq_of_size_eq e (by simp_all)]
  refine card_le_two (p := m.minFac) (Finset.forall_mem_image.2 fun n hn => ?_)
  rw [below_eq_minFac, (Finset.mem_filter.1 hn).2]

theorem card_upTo (x : ℝ) : (upTo k x).card ≤ 2 * exp x := by
  have h := sum_size_le (upTo k x) (f := fun _ => 1) (by simp)
  have : ((upTo k x).image size).card ≤ (Finset.Icc 1 ⌊exp x⌋₊).card :=
    Finset.card_le_card (Finset.image_subset_iff.2 fun n hn => Finset.mem_Icc.2
      ⟨one_le_two.trans (two_le_size n), Nat.le_floor (exp_deg n ▸ exp_le_exp.2 (mem_upTo.1 hn))⟩)
  rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.le_floor_iff (exp_pos x).le] at this
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

variable (k) in
theorem summable_deg {s : ℝ} (hs : 1 < s) : Summable fun n : Power k => exp (-s * deg n) := by
  refine summable_of_sum_le (c := 2 * ∑' m : ℕ, (m : ℝ) ^ (-s)) (fun _ => (exp_pos _).le) fun T => ?_
  simp only [← size_rpow]
  grw [sum_size_le T (f := fun m => (m : ℝ) ^ (-s)) fun _ => by positivity,
    (summable_nat_rpow.2 (neg_lt_neg hs)).sum_le_tsum _ fun _ _ => by positivity]

end AutomorphicGLn.Converse
