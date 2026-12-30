import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main
import Gln.GaussianModel.MaassForms.Variety.Order.Main

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι)

def null : Ideal 𝓕.Chow where
  carrier := {c | ∀ d, 𝓕.inter (c * d) = 0}
  zero_mem' := by simp
  add_mem' h k d := by simp [add_mul, h d, k d]
  smul_mem' a c h d := by simpa [mul_assoc, mul_left_comm] using h (a * d)

def Num : Type := 𝓕.Chow ⧸ 𝓕.null

instance : CommRing 𝓕.Num := inferInstanceAs (CommRing (𝓕.Chow ⧸ 𝓕.null))
instance : Algebra ℝ 𝓕.Num := inferInstanceAs (Algebra ℝ (𝓕.Chow ⧸ 𝓕.null))

def num : 𝓕.Chow →ₐ[ℝ] 𝓕.Num := Ideal.Quotient.mkₐ ℝ 𝓕.null

theorem num_surjective : Function.Surjective 𝓕.num := Ideal.Quotient.mk_surjective

variable {𝓕} {c c' : 𝓕.Chow} {x y : 𝓕.Num} {ξ η : 𝓕.Cl}

theorem num_eq_iff : 𝓕.num c = 𝓕.num c' ↔ ∀ d, 𝓕.inter (c * d) = 𝓕.inter (c' * d) :=
  Ideal.Quotient.eq.trans (forall_congr' fun d => by rw [sub_mul, map_sub, sub_eq_zero])

theorem inter_congr_num (h : 𝓕.num c = 𝓕.num c') : 𝓕.inter c = 𝓕.inter c' := by simpa using num_eq_iff.1 h 1

theorem vol_congr_num (h : 𝓕.num ξ = 𝓕.num η) : 𝓕.vol ξ = 𝓕.vol η := congrArg (· / _) (inter_congr_num (by simp [h]))

theorem degree_congr_num (h : 𝓕.num ξ = 𝓕.num η) (i) : 𝓕.degree i ξ = 𝓕.degree i η := num_eq_iff.1 h _

variable (𝓕) in
theorem exists_number : ∃ f : 𝓕.Num →ₗ[ℝ] ℝ, ∀ c, f (𝓕.num c) = 𝓕.inter c :=
  let ⟨g, h⟩ := 𝓕.num.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 𝓕.num_surjective)
  ⟨𝓕.inter ∘ₗ g, fun _ => inter_congr_num (LinearMap.congr_fun h _)⟩

variable (𝓕) in
@[irreducible] def number : 𝓕.Num →ₗ[ℝ] ℝ := 𝓕.exists_number.choose

theorem number_num (c) : 𝓕.number (𝓕.num c) = 𝓕.inter c := by rw [number]; exact 𝓕.exists_number.choose_spec c

theorem exists_moving_sub (c : 𝓕.Chow) : ∃ a b, Moving a ∧ Moving b ∧ c = a - b := by
  induction c using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨r⁺ • 1, r⁻ • 1, .smul (posPart_nonneg r) .one, .smul (negPart_nonneg r) .one, by
      simp [← sub_smul, Algebra.algebraMap_eq_smul_one]⟩
  | ι ξ => obtain ⟨α, β, a, b, rfl⟩ := ξ.exists_sub; exact ⟨α, β, .of a, .of b, Cl.coe_sub α β⟩
  | mul _ _ h k =>
    obtain ⟨_, _, a, b, rfl⟩ := h; obtain ⟨_, _, c, d, rfl⟩ := k
    exact ⟨_, _, (a.mul c).add (b.mul d), (a.mul d).add (b.mul c), by ring⟩
  | add _ _ h k =>
    obtain ⟨_, _, a, b, rfl⟩ := h; obtain ⟨_, _, c, d, rfl⟩ := k
    exact ⟨_, _, a.add c, b.add d, by ring⟩

instance : PartialOrder 𝓕.Num where
  le x y := ∀ d, Moving d → 𝓕.number (x * 𝓕.num d) ≤ 𝓕.number (y * 𝓕.num d)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k d m := (h d m).trans (k d m)
  le_antisymm x y h k := by
    obtain ⟨x, rfl⟩ := 𝓕.num_surjective x; obtain ⟨y, rfl⟩ := 𝓕.num_surjective y
    simp only [← map_mul, number_num] at h k
    refine num_eq_iff.2 fun d => ?_
    obtain ⟨_, _, a, b, rfl⟩ := exists_moving_sub d
    simp [mul_sub, (h _ a).antisymm (k _ a), (h _ b).antisymm (k _ b)]

theorem Num.le_def : x ≤ y ↔ ∀ d, Moving d → 𝓕.number (x * 𝓕.num d) ≤ 𝓕.number (y * 𝓕.num d) := .rfl

theorem num_le_iff : 𝓕.num c ≤ 𝓕.num c' ↔ ∀ d, Moving d → 𝓕.inter (c * d) ≤ 𝓕.inter (c' * d) := by
  simp only [Num.le_def, ← map_mul, number_num]

theorem num_nonneg_iff : 0 ≤ 𝓕.num c ↔ ∀ d, Moving d → 0 ≤ 𝓕.inter (c * d) := by simpa using num_le_iff (c := 0) (c' := c)

instance : IsOrderedAddMonoid 𝓕.Num where
  add_le_add_left _ _ h _ d m := by simpa [add_mul] using h d m

instance : IsOrderedModule ℝ 𝓕.Num := .of_smul_nonneg fun _ t _ h d m => by simpa using mul_le_mul_of_nonneg_left (h d m) t

theorem Num.mul_le_mul_moving (h : x ≤ y) (m : Moving c) : x * 𝓕.num c ≤ y * 𝓕.num c := fun d k => by simpa [mul_assoc] using h _ (m.mul k)

@[gcongr] theorem number_mono (h : x ≤ y) : 𝓕.number x ≤ 𝓕.number y := by simpa using h 1 .one

theorem inter_le_of_num (h : 𝓕.num c ≤ 𝓕.num c') : 𝓕.inter c ≤ 𝓕.inter c' := by simpa only [number_num] using number_mono h

theorem Num.le_of_forall_le_add (z : 𝓕.Num) (h : ∀ ε > (0 : ℝ), x ≤ y + ε • z) : x ≤ y := fun d m => by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => 𝓕.number (y * 𝓕.num d) + ε * 𝓕.number (z * 𝓕.num d))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  simpa [add_mul] using h ε p d m

theorem num_pow_le (a : Moving c) (b : Moving c') (h : 𝓕.num c ≤ 𝓕.num c') : ∀ m : ℕ, 𝓕.num (c ^ m) ≤ 𝓕.num (c' ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ', map_mul, map_mul]
    exact (Num.mul_le_mul_moving (num_pow_le a b h m) a).trans (mul_comm (G := 𝓕.Num) .. ▸ Num.mul_le_mul_moving h (b.pow m))

theorem vol_le_of_num (a : Nef ξ) (b : Nef η) (h : 𝓕.num ξ ≤ 𝓕.num η) : 𝓕.vol ξ ≤ 𝓕.vol η :=
  div_le_div_of_nonneg_right (inter_le_of_num (num_pow_le (.of a) (.of b) h _)) (by positivity)

variable [∀ n, Complete (Ω n)] [Nonempty ι]

theorem num_mono (h : ξ ≤ η) : 𝓕.num ξ ≤ 𝓕.num η := by
  simpa using num_nonneg_iff.2 fun _ => inter_mul_nonneg (sub_nonneg.2 h)

theorem Moving.num_nonneg (m : Moving c) : 0 ≤ 𝓕.num c := num_nonneg_iff.2 fun _ k => (m.mul k).inter_nonneg

end Maass.Varieties
