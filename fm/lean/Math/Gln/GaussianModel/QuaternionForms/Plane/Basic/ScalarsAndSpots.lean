import Gln.GaussianModel.QuaternionForms.Plane.Basic.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Splitting.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
variable {E : Type} [VField E] {s t : ℝ} {n : ℕ} {a : E}

variable (E) in
theorem radix_prime : (radix E).Prime := by unfold radix; split_ifs <;> norm_num

variable (E) in
theorem one_lt_radix : 1 < radix E := (radix_prime E).one_lt

@[simp] theorem radix_pos : 0 < radix E := (radix_prime E).pos
@[simp] theorem radix_ne_zero : radix E ≠ 0 := radix_pos.ne'
instance : NeZero (radix E) := ⟨radix_ne_zero⟩

@[simp] theorem radix_scalar_ne_zero : (radix E : Scalar E) ≠ 0 := fun h => by
  have := congrArg (algebraMap _ E) h
  rw [map_natCast, map_zero, radix] at this
  split_ifs at this with k
  · exact one_ne_zero (α := E) (by rw [← this, ← zero_add (1 : E), ← k]; norm_num)
  · exact k (by simpa using this)

theorem within_root {ζ : Scalar E} (p : n ≠ 0) (h : ζ ^ n = 1) : Within 0 0 (algebraMap _ E ζ) := by
  have key {ζ : Scalar E} (h : ζ ^ n = 1) : ((0 : ℝ) : EReal) ≤ v (algebraMap _ E ζ) := by
    have z : ζ ≠ 0 := by rintro rfl; simp [p] at h
    by_contra! l
    have k (m : ℕ) : v (algebraMap _ E (ζ ^ (m + 1))) < 0 := by
      induction m with
      | zero => simpa using l
      | succ m k => rw [pow_succ, map_mul, v_mul_of_apart .scalar (by simp [z, -map_pow]) (by simpa)]; exact Left.add_neg' k l
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p
    simpa [h, -map_pow] using k m
  have z : ζ ≠ 0 := by rintro rfl; simp [p] at h
  exact within_of_mul_eq_one (b := algebraMap _ E ζ⁻¹) (by simp [← map_mul, z]) (key h) (by simpa using key (ζ := ζ⁻¹) (by simp [h]))

namespace Spot
variable (x y : Spot E)

@[simp] theorem depth_mul : (x * y).depth = x.depth + y.depth := rfl
@[simp] theorem depth_one : (1 : Spot E).depth = 0 := rfl
@[simp] theorem depth_inv : x⁻¹.depth = -x.depth := rfl
@[simp] theorem depth_div : (x / y).depth = x.depth - y.depth := (sub_eq_add_neg ..).symm
@[simp] theorem depth_pow (n : ℕ) : (x ^ n).depth = n * x.depth := by induction n <;> simp [pow_succ, add_mul, *]
@[simp] theorem depth_zpow (n : ℤ) : (x ^ n).depth = n * x.depth := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
@[simp] theorem depth_of : (of E t).depth = t := rfl
@[simp] theorem root_mul : (x * y).root = x.root * y.root := rfl
@[simp] theorem root_one : (1 : Spot E).root = 1 := rfl
@[simp] theorem root_inv : x⁻¹.root = x.root⁻¹ := rfl
@[simp] theorem root_pow (n : ℕ) : (x ^ n).root = x.root ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem root_of : (of E t).root = 1 := rfl
@[simp] theorem of_zero : of E 0 = 1 := rfl
theorem of_add : of E (s + t) = of E s * of E t := by ext <;> simp

@[simp] theorem depth_prod {ι : Type*} (S : Finset ι) (x : ι → Spot E) : (∏ i ∈ S, x i).depth = ∑ i ∈ S, (x i).depth := by
  induction S using Finset.cons_induction <;> simp [*]

@[simp] theorem radius_pos : 0 < x.radius := Real.exp_pos _
theorem radius_mul : (x * y).radius = x.radius * y.radius := by simp [radius, ← Real.exp_add, add_comm]

variable {x y}

theorem exists_pow_eq_one (h : x.depth = 0) : ∃ n, x ^ radix E ^ n = 1 := x.isRoot.imp fun n e => by ext <;> simp [e, h]

end Spot

variable [HasScalars E]

theorem ϖ_add (s t : ℝ) : ϖ E (s + t) = ϖ E s * ϖ E t := HasScalars.ϖ_add s t
@[simp] theorem v_ϖ (s : ℝ) : v (algebraMap _ E (ϖ E s)) = s := HasScalars.v_ϖ s
@[simp] theorem ϖ_ne_zero : ϖ E s ≠ 0 := fun h => by simpa [h] using (v_ϖ (E := E) s).symm
@[simp] theorem ϖ_zero : ϖ E 0 = 1 := mul_left_cancel₀ (ϖ_ne_zero (s := 0)) (by simp [← ϖ_add])
theorem ϖ_neg (s : ℝ) : ϖ E (-s) = (ϖ E s)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← ϖ_add])
theorem ϖ_nat_mul (n : ℕ) (s : ℝ) : ϖ E (n * s) = ϖ E s ^ n := by induction n <;> simp [add_mul, ϖ_add, pow_succ, *]

theorem within_ϖ (s : ℝ) : Within s s (algebraMap _ E (ϖ E s)) :=
  within_of_mul_eq_one (b := algebraMap _ E (ϖ E (-s))) (by simp [← map_mul, ← ϖ_add]) (by simp) (by simp)

namespace Spot
variable (x y : Spot E)

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by simp [val, ϖ_add]; ring
@[simp] theorem val_one : (1 : Spot E).val = 1 := by simp [val]
@[simp] theorem val_of : (of E t).val = ϖ E t := by simp [val]
@[simp] theorem val_ne_zero : x.val ≠ 0 := by simp [val]
def valHom : Spot E →* Scalar E := ⟨⟨val, val_one⟩, val_mul⟩
@[simp] theorem val_inv : x⁻¹.val = x.val⁻¹ := map_inv valHom x
@[simp] theorem val_div : (x / y).val = x.val / y.val := map_div valHom x y
@[simp] theorem val_pow (n : ℕ) : (x ^ n).val = x.val ^ n := map_pow valHom x n
@[simp] theorem val_zpow (n : ℤ) : (x ^ n).val = x.val ^ n := map_zpow valHom x n
@[simp] theorem val_prod {ι : Type*} (S : Finset ι) (x : ι → Spot E) : (∏ i ∈ S, x i).val = ∏ i ∈ S, (x i).val := map_prod valHom x S

theorem within : Within x.depth x.depth (algebraMap _ E x.val) := by
  obtain ⟨n, e⟩ := x.isRoot
  simpa [val] using (within_root (by simp) e).mul (within_ϖ x.depth)

theorem v_smul (a : E) : v (x.val • a) = x.depth + v a := by rw [Algebra.smul_def, x.within.v_mul_left]

theorem le_v_smul : s ≤ v (x.val • a) ↔ (s - x.depth : ℝ) ≤ v a := by
  rw [v_smul]; induction v a <;> simp [-EReal.coe_sub, ← EReal.coe_add, add_comm]

theorem rks_smul (s : ℝ) (a : E) : rks s (x.val • a) = rks (s - x.depth) a := by rw [Algebra.smul_def, x.within.rks_mul_left]
theorem poleAt_smul (s : ℝ) (a : E) : poleAt s (x.val • a) = poleAt (s - x.depth) a := by rw [Algebra.smul_def, x.within.poleAt_mul_left]
theorem within_smul (h : Within s t a) : Within (x.depth + s) (x.depth + t) (x.val • a) := Algebra.smul_def x.val a ▸ x.within.mul h

theorem val_injective : Injective (val : Spot E → _) := fun x y h => by
  have d : x.depth = y.depth := by simpa [v_smul] using congrArg (fun c => v (c • (1 : E))) h
  exact Spot.ext (by simpa [val, d] using h) d

variable {x y}

theorem finite_roots (n : ℕ) (y : Spot E) : {x | x ^ radix E ^ n = y}.Finite := by
  refine .of_finite_image (f := root) ((Polynomial.nthRootsFinset (radix E ^ n) y.root).finite_toSet.subset ?_) fun x h x' k e => ?_
  · rintro _ ⟨x, rfl, rfl⟩; simp [Polynomial.mem_nthRootsFinset (pow_pos radix_pos n)]
  · exact Spot.ext e (by simpa using congrArg depth (h.trans k.symm))

@[simp] theorem mem_roots : x ∈ y.roots n ↔ x ^ radix E ^ n = y := by simp [roots, finite_roots]
theorem depth_of_mem_roots (h : x ∈ y.roots n) : x.depth = y.depth / radix E ^ n := by simp [← mem_roots.1 h]

variable (E) in
theorem exists_primitive (n : ℕ) : ∃ l : Spot E, l.depth = 0 ∧ IsPrimitiveRoot l.root (radix E ^ n) :=
  let ⟨ζ, h⟩ := HasScalars.roots (E := E) n; ⟨⟨ζ, 0, n, h.pow_eq_one⟩, rfl, h⟩

theorem exists_root (n : ℕ) (y : Spot E) : ∃ x, x ^ radix E ^ n = y := by
  obtain ⟨m, e⟩ := y.isRoot
  obtain ⟨l, d, p⟩ := exists_primitive E (n + m)
  obtain ⟨i, -, h⟩ := (p.pow (pow_pos radix_pos _) (pow_add ..)).eq_pow_of_pow_eq_one e
  exact ⟨l ^ i * of E (y.depth / radix E ^ n), by ext <;> simp [d, ← h, pow_right_comm, mul_div_cancel₀]⟩

theorem sum_roots {M : Type*} [AddCommMonoid M] {l : Spot E} (d : l.depth = 0) (p : IsPrimitiveRoot l.root (radix E ^ n)) (x : Spot E)
    (f : Spot E → M) : ∑ z ∈ (x ^ radix E ^ n).roots n, f z = ∑ i ∈ .range (radix E ^ n), f (l ^ i * x) := by
  refine (Finset.sum_nbij (l ^ · * x) (fun i _ => ?_) (fun i a j b e => ?_) (fun z m => ?_) fun _ _ => rfl).symm
  · rw [mem_roots]; ext <;> simp [d, mul_pow, pow_right_comm _ i, p.pow_eq_one]
  · exact p.pow_inj (by simpa using a) (by simpa using b) (by simpa using congrArg root e)
  · have m := mem_roots.1 m
    obtain ⟨i, a, e⟩ := p.eq_pow_of_pow_eq_one (ξ := z.root / x.root) (by rw [div_pow, ← root_pow, m]; simp)
    exact ⟨i, by simpa, Spot.ext (by simp [e]) (by simpa [d] using congrArg depth m.symm)⟩

@[simp] theorem card_roots (n : ℕ) (y : Spot E) : (y.roots n).card = radix E ^ n := by
  obtain ⟨x, rfl⟩ := exists_root n y
  obtain ⟨l, d, p⟩ := exists_primitive E n
  rw [Finset.card_eq_sum_ones, sum_roots d p]; simp

theorem sum_roots_zpow (n : ℕ) (y : Spot E) (k : ℤ) : ∑ x ∈ y.roots n, x.val ^ k =
    if (radix E : ℤ) ^ n ∣ k then (radix E : Scalar E) ^ n * y.val ^ (k / radix E ^ n) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_congr rfl (g := fun _ => y.val ^ k) fun x m => by simp [← mem_roots.1 m, zpow_mul, ← zpow_natCast]]; simp
  · obtain ⟨x, rfl⟩ := exists_root n y
    obtain ⟨l, d, p⟩ := exists_primitive E n
    have e : l.val = l.root := by simp [val, d]
    have c (i : ℕ) : (l.root ^ i) ^ k = (l.root ^ k) ^ i := by simp [← zpow_natCast, ← zpow_mul, mul_comm]
    simp only [sum_roots d p, val_mul, val_pow, mul_zpow, ← Finset.sum_mul, e, c]
    rw [geom_sum_eq (by simpa [p.zpow_eq_one_iff_dvd] using h), ← c, p.pow_eq_one]; simp

end Spot

theorem v_ϖ_smul (t : ℝ) (a : E) : v (ϖ E t • a) = t + v a := by simpa using (Spot.of E t).v_smul a
theorem le_v_ϖ_smul : s ≤ v (ϖ E t • a) ↔ (s - t : ℝ) ≤ v a := by simpa using (Spot.of E t).le_v_smul
theorem rks_ϖ_smul (s t : ℝ) (a : E) : rks s (ϖ E t • a) = rks (s - t) a := by simpa using (Spot.of E t).rks_smul s a
theorem poleAt_ϖ_smul (s t : ℝ) (a : E) : poleAt s (ϖ E t • a) = poleAt (s - t) a := by simpa using (Spot.of E t).poleAt_smul s a

end QuaternionForms
