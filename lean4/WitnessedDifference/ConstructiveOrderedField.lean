import Init.Grind

/-! Constructive order/arithmetic support for the F2 calculus proof.
The primitive host is the same linearly ordered field. Decidable comparison
is explicit; no classical trichotomy or arithmetic automation is used. -/
namespace WitnessedDifference.ConstructiveOrderedField
open Lean.Grind Std
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

theorem le_of_not_le {a b : R} (h : ¬ a ≤ b) : b ≤ a :=
  (le_total (a:=a) (b:=b)).resolve_left h

theorem lt_of_not_le {a b : R} (h : ¬ a ≤ b) : b < a :=
  lt_iff_le_and_not_ge.mpr ⟨le_of_not_le h,h⟩

theorem le_of_not_lt {a b : R} (h : ¬ a < b) : b ≤ a := by
  by_cases hba : b ≤ a
  · exact hba
  · exact False.elim (h (lt_of_not_le hba))

theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  lt_iff_le_and_not_ge.mpr ⟨hle,fun h => hne (le_antisymm hle h)⟩

theorem not_lt_of_le {a b : R} (h : a ≤ b) : ¬ b < a :=
  fun hn => (lt_iff_le_and_not_ge.mp hn).2 h

instance decidableEq : DecidableEq R := fun a b =>
  if hab : a ≤ b then
    if hba : b ≤ a then isTrue (le_antisymm hab hba)
    else isFalse (fun he => hba (he ▸ le_refl a))
  else isFalse (fun he => hab (he ▸ le_refl a))

instance decidableLT : DecidableLT R := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_and_not_ge.symm

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  by_cases haz : a ≤ 0
  · have he := le_antisymm ha haz
    rw [← he,Semiring.zero_mul]
    exact le_refl 0
  · by_cases hbz : b ≤ 0
    · have he := le_antisymm hb hbz
      rw [← he,Semiring.mul_zero]
      exact le_refl 0
    · exact Preorder.le_of_lt (OrderedRing.mul_pos (lt_of_not_le haz) (lt_of_not_le hbz))

theorem sub_mul (a b c : R) : (a-b)*c = a*c-b*c := by
  simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]

theorem mul_sub (a b c : R) : a*(b-c) = a*b-a*c := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

theorem mul_le_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c := by
  have hs := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hab) hc
  rw [sub_mul] at hs
  exact OrderedAdd.sub_nonneg_iff.mp hs

theorem mul_le_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b := by
  simpa only [CommRing.mul_comm] using mul_le_right hab hc

theorem mul_nonpos_of_nonneg_of_nonpos {a b : R} (ha : 0 ≤ a) (hb : b ≤ 0) : a*b ≤ 0 := by
  simpa only [Semiring.mul_zero] using mul_le_left hb ha

theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a*b ≤ 0 := by
  simpa only [Semiring.zero_mul] using mul_le_right ha hb

theorem mul_nonneg_of_nonpos_of_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a*b := by
  have ht := mul_nonneg (OrderedAdd.neg_nonneg_iff.mpr ha) (OrderedAdd.neg_nonneg_iff.mpr hb)
  simpa only [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg] using ht

theorem inv_pos {a : R} (ha : 0 < a) : 0 < a⁻¹ := by
  by_cases hi : a⁻¹ ≤ 0
  · have hm := mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt ha) hi
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt ha)] at hm
    exact False.elim (not_lt_of_le hm OrderedRing.zero_lt_one)
  · exact lt_of_not_le hi

instance addAssociative : Std.Associative (fun a b : R => a+b) := ⟨Semiring.add_assoc⟩
instance addCommutative : Std.Commutative (fun a b : R => a+b) := ⟨Semiring.add_comm⟩
instance mulAssociative : Std.Associative (fun a b : R => a*b) := ⟨Semiring.mul_assoc⟩
instance mulCommutative : Std.Commutative (fun a b : R => a*b) := ⟨CommRing.mul_comm⟩

theorem sub_add_sub_cancel (a b c : R) : (a-b)+(b-c)=a-c := by
  simp only [Ring.sub_eq_add_neg]
  rw [Semiring.add_assoc,← Semiring.add_assoc (-b),AddCommGroup.neg_add_cancel,AddCommMonoid.zero_add]

theorem add_sub_add (x a y b : R) : (x-a)+(y-b)=(x+y)-(a+b) := by
  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add]
  ac_rfl

theorem product_sub (x a y b : R) : (x-a)*y+a*(y-b)=x*y-a*b := by
  rw [sub_mul,mul_sub]
  exact sub_add_sub_cancel _ _ _

theorem product_error (x a y b : R) :
    (x-a)*(y-b)+(x-a)*b+(y-b)*a=x*y-a*b := by
  rw [← Semiring.left_distrib,AddCommGroup.sub_add_cancel]
  rw [CommRing.mul_comm (y-b) a]
  exact product_sub x a y b

theorem quotient_add (x y h : R) : x/h+y/h=(x+y)/h := by
  simp only [Field.div_eq_mul_inv,Semiring.right_distrib]

theorem quotient_product_sub (x a y b h : R) :
    ((x-a)/h)*y+a*((y-b)/h)=(x*y-a*b)/h := by
  simp only [Field.div_eq_mul_inv]
  calc
    (x-a)*h⁻¹*y+a*((y-b)*h⁻¹) = ((x-a)*y+a*(y-b))*h⁻¹ := by
      rw [Semiring.right_distrib]
      ac_rfl
    _ = (x*y-a*b)*h⁻¹ := by rw [product_sub]

theorem sub_nonpos {a b : R} (hab : a ≤ b) : a-b ≤ 0 := by
  have ht := OrderedAdd.add_le_left hab (-b)
  simpa only [Ring.sub_eq_add_neg,AddCommGroup.add_neg_cancel] using ht

theorem neg_lt_neg {a b : R} (hab : a < b) : -b < -a :=
  OrderedAdd.neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hab)

end WitnessedDifference.ConstructiveOrderedField
