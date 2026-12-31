import Mathlib

namespace RamanujanBound.Formal.Periodic
open AddMonoidAlgebra

abbrev Grid (d : ℕ) := Fin d → ℤ
abbrev Laurent (R : Type*) [Ring R] (d : ℕ) := AddMonoidAlgebra R (Grid d)

variable {R : Type*} [Ring R] {d : ℕ} {S T U : Set (Grid d)} {f g : Laurent R d} {α β : Grid d}

variable (R) in
noncomputable abbrev LaurentSupportedIn (S : Set (Grid d)) : Submodule R (Laurent R d) := supported R R S

theorem mem_on : f ∈ LaurentSupportedIn R S ↔ ∀ α, f.coeff α ≠ 0 → α ∈ S := by simp [mem_supported, Set.subset_def]

theorem single_mem_on (h : α ∈ S) (r : R) : single α r ∈ LaurentSupportedIn R S := Finsupp.single_mem_supported R r h

theorem mul_mem_on (hf : f ∈ LaurentSupportedIn R S) (hg : g ∈ LaurentSupportedIn R T) (h : ∀ α ∈ S, ∀ β ∈ T, α + β ∈ U) : f * g ∈ LaurentSupportedIn R U := fun γ m => by
  obtain ⟨α, a, β, b, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset f g m)
  exact h α (hf a) β (hg b)

open Pointwise in
theorem mul_mem_add (hf : f ∈ LaurentSupportedIn R S) (hg : g ∈ LaurentSupportedIn R T) : f * g ∈ LaurentSupportedIn R (S + T) := mul_mem_on hf hg fun _ a _ => Set.add_mem_add a

theorem shift_mem_on (hf : f ∈ LaurentSupportedIn R S) (h : ∀ β ∈ S, α + β ∈ T) : single α 1 * f ∈ LaurentSupportedIn R T :=
  mul_mem_on (single_mem_on (Set.mem_singleton α) 1) hf (by simpa)

theorem fg_on (h : S.Finite) : (LaurentSupportedIn R S).FG := by
  rw [LaurentSupportedIn, supported_eq_span_single]; exact Submodule.fg_span (h.image _)

noncomputable def co (α : Grid d) : Laurent R d →ₗ[R] R := Finsupp.lapply α ∘ₗ (coeffLinearEquiv R).toLinearMap

@[simp] theorem co_apply : co α f = f.coeff α := rfl

noncomputable def box (d : ℕ) (a b : ℤ) : Finset (Grid d) := Fintype.piFinset fun _ => .Ico a b
noncomputable def ball (d r : ℕ) : Finset (Grid d) := Fintype.piFinset fun _ => .Icc (-r) r

@[simp] theorem mem_box {a b : ℤ} : α ∈ box d a b ↔ ∀ i, a ≤ α i ∧ α i < b := by simp [box]
@[simp] theorem mem_ball {r : ℕ} : α ∈ ball d r ↔ ∀ i, -r ≤ α i ∧ α i ≤ r := by
  simp only [ball, Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_box {a b : ℤ} (n : ℕ) (h : b - a = n) : (box d a b).card = n ^ d := by simp [box, h]

theorem eventually_mem_on (f : Laurent R d) : ∀ᶠ r in .atTop, f ∈ LaurentSupportedIn R (ball d r : Set (Grid d)) := by
  refine (Filter.eventually_all_finset f.coeff.support).2 fun α _ => ?_
  simp only [Finset.mem_coe, mem_ball, Filter.eventually_all]
  exact fun i => (Filter.eventually_ge_atTop (α i).natAbs).mono fun r h => by omega

noncomputable def up (q : ℕ) : Laurent R d →+* Laurent R d := mapDomainRingHom R (nsmulAddMonoidHom q)

variable {q : ℕ}

@[simp] theorem up_single (r : R) : up q (single α r) = single (q • α) r := mapDomain_single

@[simp] theorem up_one : up 1 f = f := by induction f using induction_linear <;> simp_all

theorem up_mul (p : ℕ) : up (q * p) f = up q (up p f) := by
  induction f using induction_linear <;> simp_all only [map_zero, map_add, up_single, mul_smul]

theorem up_mem_on (hf : f ∈ LaurentSupportedIn R S) (h : ∀ α ∈ S, q • α ∈ T) : up q f ∈ LaurentSupportedIn R T := fun γ m => by
  obtain ⟨α, a, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  exact h α (hf a)

variable [NeZero q]

variable (q) in
noncomputable def down : Laurent R d →+ Laurent R d := comapDomainAddMonoidHom (q • ·) (nsmul_right_injective (NeZero.ne q))

theorem coeff_down : (down q f).coeff α = f.coeff (q • α) := rfl

theorem down_mul_up : down q (f * up q g) = down q f * g := by
  induction g using induction_linear with
  | zero => simp
  | add => simp_all [mul_add]
  | single α r => ext β; simp only [up_single, coeff_down, coeff_mul_single_apply, smul_add, smul_neg]

end RamanujanBound.Formal.Periodic
