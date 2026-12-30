import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.FreeRing

noncomputable section
namespace SteinbergForms.Filling.Stokes
variable {R A B : Type*} [Ring R] [Ring A] [Ring B] (ρ : R →+* A) (U : Submonoid R)

structure Numerators (P : AddSubgroup R) : Prop where
  mul_mem {q u} : q ∈ P → u ∈ U → q * u ∈ P
  swap {p q} : p ∈ U → q ∈ P → ∃ u ∈ U, ∃ w ∈ P, ρ p * ρ w = ρ q * ρ u

def IsFrac (P : AddSubgroup R) (a : A) : Prop := ∃ u ∈ U, ∃ q ∈ P, a * ρ u = ρ q

variable {ρ U} {P P' Q : AddSubgroup R} {a b : A}

theorem isFrac {q} (m : q ∈ P) : IsFrac ρ U P (ρ q) := ⟨1, one_mem _, q, m, by simp⟩
theorem IsFrac.mono (l : P ≤ Q) : IsFrac ρ U P a → IsFrac ρ U Q a | ⟨u, i, q, m, e⟩ => ⟨u, i, q, l m, e⟩

theorem IsFrac.mul (o : Numerators ρ U P') (h : ∀ q ∈ P, ∀ w ∈ P', q * w ∈ Q) : IsFrac ρ U P a → IsFrac ρ U P' b → IsFrac ρ U Q (a * b)
  | ⟨p, i, q, m, e⟩, ⟨p', i', q', m', e'⟩ =>
    let ⟨u, j, w, n, f⟩ := o.swap i m'
    ⟨_, mul_mem i' j, _, h q m w n, by rw [map_mul, map_mul, ← e, mul_assoc a (ρ p), f, ← e']; simp only [mul_assoc]⟩

theorem IsFrac.add (o : Numerators ρ U Q) (l : ∀ u ∈ U, u ∈ Q) (h : ∀ q ∈ P, ∀ w ∈ Q, q * w ∈ P) : IsFrac ρ U P a → IsFrac ρ U P b → IsFrac ρ U P (a + b)
  | ⟨p, i, q, m, e⟩, ⟨p', i', q', m', e'⟩ =>
    let ⟨u, j, w, n, f⟩ := o.swap i (l _ i')
    ⟨_, mul_mem i' j, _, add_mem (h q m w n) (h q' m' u (l u j)), by simp [← e, ← e', add_mul, mul_assoc, f]⟩

theorem exists_denominator (o : Numerators ρ U ⊤) {α : Type*} (s : Finset α) {a : α → A} (h : ∀ j, IsFrac ρ U ⊤ (a j)) :
    ∃ u ∈ U, ∀ j ∈ s, ∃ q, a j * ρ u = ρ q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | cons j s _ k =>
    obtain ⟨u, i, k⟩ := k
    obtain ⟨v, m, q, -, e⟩ := (h j).mul (Q := ⊤) o (by simp) (isFrac (q := u) trivial)
    exact ⟨_, mul_mem i m, (Finset.forall_mem_cons ..).2 ⟨⟨q, by simp [← e, mul_assoc]⟩, fun j m =>
      let ⟨q, e⟩ := k j m; ⟨q * v, by simp [← e, mul_assoc]⟩⟩⟩

namespace Numerators
variable (o : Numerators ρ U ⊤)

def ring : Subring A where
  carrier := {a | IsFrac ρ U ⊤ a}
  zero_mem' := map_zero ρ ▸ isFrac trivial
  one_mem' := map_one ρ ▸ isFrac trivial
  neg_mem' := fun ⟨u, i, q, _, e⟩ => ⟨u, i, -q, trivial, by simp [e]⟩
  mul_mem' := IsFrac.mul o (by simp)
  add_mem' {a b} h k := by
    obtain ⟨u, i, e⟩ := exists_denominator o .univ (a := (cond · a b)) (Bool.rec k h)
    obtain ⟨q, x⟩ := e true (by simp); obtain ⟨w, y⟩ := e false (by simp)
    exact ⟨u, i, q + w, trivial, by simp [← x, ← y, add_mul]⟩

def incl : R →+* o.ring := ρ.codRestrict _ fun _ => isFrac trivial

@[simp] theorem val_incl (q) : (o.incl q).1 = ρ q := rfl

end Numerators

variable (U) (N : Set R)

open FreeRing (of) in
inductive Inverts : FreeRing (R ⊕ U) → FreeRing (R ⊕ U) → Prop
  | one : Inverts (of (.inl 1)) 1
  | add (a b : R) : Inverts (of (.inl (a + b))) (of (.inl a) + of (.inl b))
  | mul (a b : R) : Inverts (of (.inl (a * b))) (of (.inl a) * of (.inl b))
  | zero {a : R} : a ∈ N → Inverts (of (.inl a)) 0
  | left (u : U) : Inverts (of (.inl u) * of (.inr u)) 1
  | right (u : U) : Inverts (of (.inr u) * of (.inl u)) 1

def toLocal : R →+* RingQuot (Inverts U N) := .mk' ⟨⟨fun a => RingQuot.mkRingHom _ (.of (.inl a)), (RingQuot.mkRingHom_rel .one).trans (map_one _)⟩,
  fun a b => (RingQuot.mkRingHom_rel (.mul a b)).trans (map_mul ..)⟩ fun a b => (RingQuot.mkRingHom_rel (.add a b)).trans (map_add ..)

variable {U N}

theorem toLocal_eq {a b : R} (h : a - b ∈ N) : toLocal U N a = toLocal U N b := sub_eq_zero.1 ((map_sub ..).symm.trans ((RingQuot.mkRingHom_rel (.zero h)).trans (map_zero _)))

theorem isUnit_toLocal {u} (h : u ∈ U) : IsUnit (toLocal U N u) := ⟨⟨_, RingQuot.mkRingHom _ (.of (.inr ⟨u, h⟩)),
  by simpa using! RingQuot.mkRingHom_rel (Inverts.left (N := N) ⟨u, h⟩), by simpa using! RingQuot.mkRingHom_rel (Inverts.right (N := N) ⟨u, h⟩)⟩, rfl⟩

theorem exists_fromLocal (τ : R →+* B) (ker : ∀ a ∈ N, τ a = 0) (unit : ∀ u ∈ U, IsUnit (τ u)) : ∃ φ : RingQuot (Inverts U N) →+* B, ∀ a, φ (toLocal U N a) = τ a :=
  ⟨RingQuot.lift ⟨FreeRing.lift (Sum.elim τ fun u => ↑(unit u u.2).unit⁻¹), fun _ _ h => by cases h <;> simp [*]⟩,
    fun _ => (RingQuot.lift_mkRingHom_apply ..).trans (by simp)⟩

end SteinbergForms.Filling.Stokes
