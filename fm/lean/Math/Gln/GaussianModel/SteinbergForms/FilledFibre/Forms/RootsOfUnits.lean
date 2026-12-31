import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SteinbergForms.Filling
open Filter
open scoped Nat
variable {A V : Type} [Ring A] [AddCommGroup V] [Module ℚ V]

structure Roomy (sec : V → AddSubgroup A) : Prop where
  one_mem : 1 ∈ sec 0
  mul_mem {D E a b} : a ∈ sec D → b ∈ sec E → a * b ∈ sec (D + E)
  packing (k : ℕ) {Z : Set A} : Z.Countable → ∃ u w : Fin (k + 1) → A, (∀ i, u i ∈ sec 0 ∧ u i ∈ Z.centralizer) ∧ (∀ i, w i ∈ sec 0 ∧ w i ∈ Z.centralizer) ∧
    (∀ l i j, u l * (w i * u j) = if i = j then u l else 0) ∧ ∑ i, u i * w i = 1

structure IsUnitOf (sec : V → AddSubgroup A) (Z : Set A) (D : V) (u : Aˣ) : Prop where
  mem : u.1 ∈ sec D
  inv_mem : u⁻¹.1 ∈ sec (-D)
  comm : ∀ z ∈ Z, Commute z u.1

variable {sec : V → AddSubgroup A} {Z : Set A} {D E : V} {u v : Aˣ}

omit [Module ℚ V] in
theorem IsUnitOf.inv (h : IsUnitOf sec Z D u) : IsUnitOf sec Z (-D) u⁻¹ := ⟨h.2, by simpa using h.1, fun z m => (h.3 z m).units_inv_right⟩
omit [Module ℚ V] in
theorem IsUnitOf.mono {Z'} (h : IsUnitOf sec Z' D u) (l : Z ⊆ Z') : IsUnitOf sec Z D u := ⟨h.1, h.2, fun z m => h.3 z (l m)⟩

namespace Roomy
variable (h : Roomy sec)
include h

section
omit [Module ℚ V]
theorem one : IsUnitOf sec Z 0 1 := ⟨h.one_mem, by simpa using h.one_mem, by simp⟩
theorem mul (a : IsUnitOf sec Z D u) (b : IsUnitOf sec Z E v) : IsUnitOf sec Z (D + E) (u * v) :=
  ⟨h.mul_mem a.1 b.1, by simpa using h.mul_mem b.2 a.2, fun z m => (a.3 z m).mul_right (b.3 z m)⟩
theorem pow (a : IsUnitOf sec Z D u) (k : ℕ) : IsUnitOf sec Z (k • D) (u ^ k) := by
  induction k with
  | zero => simpa using h.one
  | succ k i => rw [succ_nsmul, pow_succ]; exact h.mul i a
theorem zpow (a : IsUnitOf sec Z D u) (k : ℤ) : IsUnitOf sec Z (k • D) (u ^ k) := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [by simpa using h.pow a k, by simpa using (h.pow a k).inv]

theorem exists_companion (c : Z.Countable) {y} (a : IsUnitOf sec Z 0 y) (k : ℕ) : ∃ r, IsUnitOf sec Z 0 r ∧ r ^ (k + 1) = y := by
  obtain ⟨u, w, mu, mw, rel, sum⟩ := h.packing k (c.insert y.1)
  let R : Subring A := { sec 0 with one_mem' := h.one_mem, mul_mem' := fun a b => by simpa using h.mul_mem a b } ⊓ .centralizer Z
  have mu' (i) : u i ∈ R := ⟨(mu i).1, fun z m => (mu i).2 z (.inr m)⟩
  have mw' (i) : w i ∈ R := ⟨(mw i).1, fun z m => (mw i).2 z (.inr m)⟩
  have cy (i j) : Commute y.1 (u i * w j) := .mul_right ((mu i).2 _ (.inl rfl)) ((mw j).2 _ (.inl rfl))
  let r := ∑ i : Fin k, u i.succ * w i.castSucc + y * (u 0 * w (.last k))
  have m : r ∈ R := add_mem (sum_mem fun _ _ => R.mul_mem (mu' _) (mw' _)) (R.mul_mem ⟨a.1, a.3⟩ (R.mul_mem (mu' _) (mw' _)))
  have comm : Commute y.1 r := .add_right (.sum_right _ _ _ fun _ _ => cy ..) (.mul_right rfl (cy ..))
  have step (i) : u i = r ^ i.1 * u 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i e => rw [Fin.val_succ, pow_succ', mul_assoc, ← Fin.val_castSucc, ← e]; simp [r, add_mul, Finset.sum_mul, mul_assoc, rel, (Fin.castSucc_ne_last i).symm]
  have last : r ^ (k + 1) * u 0 = y * u 0 := by
    rw [pow_succ', mul_assoc, ← show _ = r ^ k * _ from step (.last k)]; simp [r, add_mul, Finset.sum_mul, mul_assoc, rel]
  have all (i) : r ^ (k + 1) * u i = y * u i := by rw [step, (Commute.pow_pow_self r _ _).left_comm, last, (comm.pow_right _).left_comm]
  have e : r ^ (k + 1) = y := by rw [← mul_one (r ^ _), ← mul_one y.1, ← sum]; simp only [Finset.mul_sum, ← mul_assoc, all]
  clear_value r
  obtain ⟨r, rfl⟩ := isUnit_pow_succ_iff.1 (e ▸ y.isUnit)
  obtain rfl : r ^ (k + 1) = y := Units.ext e
  exact ⟨r, ⟨m.1, by
    simpa only [pow_succ', mul_inv_rev, Units.val_mul, Units.mul_inv_cancel_left, zero_add] using h.mul_mem (a := (r ^ k).1) (R.pow_mem m k).1 a.2, m.2⟩, rfl⟩
end

theorem exists_line (c : Z.Countable) (units : ∀ (q : ℚ) (Z : Set A), Z.Countable → ∃ u, IsUnitOf sec Z (q • D) u) :
    ∃ φ : ℚ → Aˣ, (∀ q, IsUnitOf sec Z (q • D) (φ q)) ∧ ∀ p q, φ (p + q) = φ p * φ q := by
  have root (k : ℕ) (u) (a : IsUnitOf sec Z ((k ! : ℚ)⁻¹ • D) u) : ∃ r, IsUnitOf sec Z (((k + 1)! : ℚ)⁻¹ • D) r ∧ r ^ (k + 1) = u := by
    obtain ⟨z, b⟩ := units ((k + 1)! : ℚ)⁻¹ _ (c.insert u.1)
    have y := h.mul (Z := insert z.1 Z) (h.pow ⟨b.1, b.2, Set.forall_mem_insert.2 ⟨rfl, fun x m => b.3 x (.inr m)⟩⟩ (k + 1)).inv
      ⟨a.1, a.2, Set.forall_mem_insert.2 ⟨(b.3 _ (.inl rfl)).symm, a.3⟩⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ (by positivity), neg_add_cancel] at y
    obtain ⟨r, m, e⟩ := h.exists_companion (c.insert _) y k
    exact ⟨z * r, by simpa using h.mul (b.mono (Set.subset_insert ..)) (m.mono (Set.subset_insert ..)),
      by rw [(m.3 _ (.inl rfl)).units_of_val.mul_pow, e, mul_inv_cancel_left]⟩
  choose! f a e using root
  obtain ⟨u, b⟩ := units 1 Z c
  let s (k : ℕ) : Aˣ := k.rec u f
  have mem (k : ℕ) : IsUnitOf sec Z ((k ! : ℚ)⁻¹ • D) (s k) := k.rec (by simpa [s] using b) fun k => a k _
  have ex (q : ℚ) : ∃ x, ∀ᶠ k : ℕ in atTop, ∃ j : ℤ, j = q * k ! ∧ x = s k ^ j := by
    obtain ⟨d, r⟩ := Nat.dvd_factorial q.den_pos le_rfl
    refine ⟨_, eventually_atTop.2 ⟨q.den, Nat.le_induction ⟨q.num * d, by simp [r, ← mul_assoc], rfl⟩ fun k _ ⟨j, a, b⟩ => ⟨(k + 1 : ℕ) * j, ?_, ?_⟩⟩⟩
    · push_cast [a, Nat.factorial_succ]; ring
    · rw [b, zpow_mul, zpow_natCast]; exact congrArg (· ^ j) (e k _ (mem k)).symm
  choose φ e using ex
  refine ⟨φ, fun q => ?_, fun p q => ?_⟩
  · obtain ⟨k, j, a, b⟩ := (e q).exists
    simpa [b, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, a, Nat.factorial_ne_zero] using h.zpow (mem k) j
  · obtain ⟨k, ⟨i, a, x⟩, ⟨j, b, y⟩, l, c, z⟩ := ((e p).and ((e q).and (e (p + q)))).exists
    rw [x, y, z, ← zpow_add, show l = i + j from Int.cast_injective (α := ℚ) (by push_cast; linarith)]

theorem exists_char {α : Type} (D : α → V) (units : ∀ i (q : ℚ) (Z : Set A), Z.Countable → ∃ u, IsUnitOf sec Z (q • D i) u) [Fintype α] :
    ∃ φ : AddChar (α → ℚ) A, ∀ x, φ x ∈ sec (∑ i, x i • D i) := by
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨1, fun _ => h.one_mem⟩
  | cons i s _ ih =>
    obtain ⟨φ, m⟩ := ih
    obtain ⟨ψ, a, e⟩ := h.exists_line (Set.countable_range φ) (units i)
    refine ⟨⟨fun x => ψ (x i) * φ x, by simpa using e 0 0, fun x y => ?_⟩, fun x => by rw [Finset.sum_cons]; exact h.mul_mem (a _).1 (m x)⟩
    rw [Pi.add_apply, e, φ.map_add_eq_mul, Units.val_mul, ((a _).3 _ ⟨x, rfl⟩).mul_mul_mul_comm]
end Roomy

end SteinbergForms.Filling
