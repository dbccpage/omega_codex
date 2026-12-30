import Mathlib

noncomputable section
namespace AbelianMotives.Flags

structure Val (α : Type*) [Lattice α] where
  eval : α → ℝ
  mono : Monotone eval
  add (x y : α) : eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

namespace Val
variable {α : Type*} [Lattice α]
instance : CoeFun (Val α) fun _ => α → ℝ := ⟨eval⟩
variable (v : Val α) (x y z w : α)

protected def gap : ℝ := v x - v (x ⊓ y)
protected def d1 : ℝ := v.gap x y + v.gap y x

theorem gap_eq : v.gap x y = v x - v (x ⊓ y) := rfl
theorem gap_eq_sup : v.gap x y = v (x ⊔ y) - v y := by
  linarith [v.gap_eq x y, v.add x y]
theorem gap_nonneg : 0 ≤ v.gap x y := sub_nonneg.2 (v.mono inf_le_left)
@[simp] theorem gap_self : v.gap x x = 0 := by
  rw [v.gap_eq, inf_idem, sub_self]
theorem gap_inf : v.gap x (x ⊓ y) = v.gap x y := by
  rw [v.gap_eq, v.gap_eq, inf_left_idem]
theorem gap_of_le {x y : α} (h : x ≤ y) : v.gap x y = 0 := by
  rw [v.gap_eq, inf_eq_left.2 h, sub_self]
theorem gap_of_ge {x y : α} (h : y ≤ x) : v.gap x y = v x - v y := by
  rw [v.gap_eq, inf_eq_right.2 h]
theorem gap_mono_left {x y : α} (h : x ≤ y) (z : α) : v.gap x z ≤ v.gap y z := by
  rw [v.gap_eq_sup, v.gap_eq_sup]
  exact sub_le_sub_right (v.mono (sup_le_sup_right h z)) _
theorem gap_anti_right {y z : α} (h : y ≤ z) : v.gap x z ≤ v.gap x y :=
  sub_le_sub_left (v.mono (inf_le_inf_left x h)) _
theorem gap_mono {x y z w : α} (h : x ≤ z) (k : w ≤ y) : v.gap x y ≤ v.gap z w :=
  (v.gap_anti_right x k).trans (v.gap_mono_left h w)
theorem sub_le_gap : v x - v y ≤ v.gap x y := sub_le_sub_left (v.mono inf_le_right) _
theorem gap_triangle : v.gap x z ≤ v.gap x y + v.gap y z := by
  have a := v.gap_mono (le_sup_left : x ≤ x ⊔ y) (inf_le_right : y ⊓ z ≤ z)
  rw [v.gap_of_ge (inf_le_left.trans le_sup_right : y ⊓ z ≤ x ⊔ y)] at a
  linarith [v.gap_eq_sup x y, v.gap_eq y z]
theorem gap_inf_right_le : v.gap (x ⊓ z) (y ⊓ z) ≤ v.gap x y := by
  have e : x ⊓ z ⊓ (y ⊓ z) = x ⊓ z ⊓ y := by rw [inf_comm y z, ← inf_assoc, inf_right_idem]
  have := v.gap_mono_left (inf_le_left : x ⊓ z ≤ x) y
  rwa [v.gap_eq (x ⊓ z) y, ← e, ← v.gap_eq] at this
theorem gap_sup_right_le : v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  have e : x ⊔ z ⊔ (y ⊔ z) = x ⊔ (y ⊔ z) := by rw [sup_assoc, sup_eq_right.2 (le_sup_right : z ≤ y ⊔ z)]
  have := v.gap_anti_right x (le_sup_left : y ≤ y ⊔ z)
  rwa [v.gap_eq_sup x (y ⊔ z), ← e, ← v.gap_eq_sup] at this
theorem gap_inf_left_le : v.gap (x ⊓ y) (x ⊓ z) ≤ v.gap y z := by
  simpa only [inf_comm _ x] using v.gap_inf_right_le y z x
theorem gap_sup_left_le : v.gap (x ⊔ y) (x ⊔ z) ≤ v.gap y z := by
  simpa only [sup_comm _ x] using v.gap_sup_right_le y z x
theorem gap_inf_le : v.gap (x ⊓ y) (z ⊓ w) ≤ v.gap x z + v.gap y w := by
  linarith [v.gap_triangle (x ⊓ y) (x ⊓ w) (z ⊓ w), v.gap_inf_left_le x y w, v.gap_inf_right_le x z w]
theorem gap_sup_le : v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w := by
  linarith [v.gap_triangle (x ⊔ y) (x ⊔ w) (z ⊔ w), v.gap_sup_left_le x y w, v.gap_sup_right_le x z w]
theorem gap_add_source : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  have := v.gap_sup_le x y z z
  rwa [sup_idem] at this
theorem gap_add_target : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  have := v.gap_inf_le x x y z
  rwa [inf_idem] at this
theorem d1_eq : v.d1 x y = v.gap x y + v.gap y x := rfl
theorem gap_le_d1 : v.gap x y ≤ v.d1 x y := le_add_of_nonneg_right (v.gap_nonneg y x)
theorem d1_eq_sub : v.d1 x y = v (x ⊔ y) - v (x ⊓ y) := by
  rw [v.d1_eq, v.gap_eq_sup x y, v.gap_eq y x, inf_comm y x]
  ring
theorem d1_comm : v.d1 x y = v.d1 y x := by
  rw [v.d1_eq_sub, v.d1_eq_sub, sup_comm, inf_comm]
theorem d1_nonneg : 0 ≤ v.d1 x y :=
  (v.gap_nonneg x y).trans (v.gap_le_d1 x y)
@[simp] theorem d1_self : v.d1 x x = 0 := by
  rw [v.d1_eq, v.gap_self, add_zero]
theorem d1_triangle : v.d1 x z ≤ v.d1 x y + v.d1 y z := by
  simp only [v.d1_eq]
  linarith [v.gap_triangle x y z, v.gap_triangle z y x]
theorem abs_sub_le_d1 : |v x - v y| ≤ v.d1 x y := by
  refine abs_sub_le_iff.2 ⟨(v.sub_le_gap x y).trans (v.gap_le_d1 x y), ?_⟩
  rw [v.d1_comm]
  exact (v.sub_le_gap y x).trans (v.gap_le_d1 y x)
theorem d1_inf_le : v.d1 (x ⊓ y) (z ⊓ w) ≤ v.d1 x z + v.d1 y w := by
  simp only [v.d1_eq]
  linarith [v.gap_inf_le x y z w, v.gap_inf_le z w x y]
theorem d1_sup_le : v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w := by
  simp only [v.d1_eq]
  linarith [v.gap_sup_le x y z w, v.gap_sup_le z w x y]

end Val
end AbelianMotives.Flags
