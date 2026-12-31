import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.StellarSubdivision
import Mathlib.Algebra.BigOperators.Fin

namespace SteinbergForms.Minors
open Finset

section PL
variable {X Y α : Type*} {B B' : Set (X → ℝ)} {f g : X → ℝ}

inductive IsPiecewiseLinear₃ (B : Set (X → ℝ)) : (X → ℝ) → Prop
  | protected one : IsPiecewiseLinear₃ B fun _ => 1
  | of_mem {f : X → ℝ} : f ∈ B → IsPiecewiseLinear₃ B f
  | protected smul (c : ℚ) {f : X → ℝ} : IsPiecewiseLinear₃ B f → IsPiecewiseLinear₃ B fun x => c * f x
  | protected add {f g : X → ℝ} : IsPiecewiseLinear₃ B f → IsPiecewiseLinear₃ B g → IsPiecewiseLinear₃ B fun x => f x + g x
  | protected sup {f g : X → ℝ} : IsPiecewiseLinear₃ B f → IsPiecewiseLinear₃ B g → IsPiecewiseLinear₃ B fun x => f x ⊔ g x

namespace IsPiecewiseLinear₃

theorem congr (h : IsPiecewiseLinear₃ B f) (e : ∀ x, f x = g x) : IsPiecewiseLinear₃ B g := funext e ▸ h

protected theorem const (c : ℚ) : IsPiecewiseLinear₃ B fun _ => c := by simpa using IsPiecewiseLinear₃.one.smul c

protected theorem zero : IsPiecewiseLinear₃ B fun _ => 0 := by simpa using IsPiecewiseLinear₃.const 0

protected theorem neg (h : IsPiecewiseLinear₃ B f) : IsPiecewiseLinear₃ B fun x => -f x := by simpa using h.smul (-1)

protected theorem sub (h : IsPiecewiseLinear₃ B f) (k : IsPiecewiseLinear₃ B g) : IsPiecewiseLinear₃ B fun x => f x - g x := by simpa [sub_eq_add_neg] using h.add k.neg

protected theorem inf (h : IsPiecewiseLinear₃ B f) (k : IsPiecewiseLinear₃ B g) : IsPiecewiseLinear₃ B fun x => f x ⊓ g x := by simpa [max_neg_neg] using (h.neg.sup k.neg).neg

protected theorem sum (s : Finset α) {f : α → X → ℝ} (h : ∀ a ∈ s, IsPiecewiseLinear₃ B (f a)) : IsPiecewiseLinear₃ B fun x => ∑ a ∈ s, f a x := by
  simpa [sum_fn] using sum_induction f (IsPiecewiseLinear₃ B) (fun _ _ => .add) .zero h

protected theorem sup' {s : Finset α} (n : s.Nonempty) {f : α → X → ℝ} (h : ∀ a ∈ s, IsPiecewiseLinear₃ B (f a)) : IsPiecewiseLinear₃ B fun x => s.sup' n (f · x) :=
  (sup'_induction n f (p := IsPiecewiseLinear₃ B) (fun _ a _ b => a.sup b) h).congr (by simp)

theorem of_greatest {s : Finset α} {φ : α → X → ℝ} (h : ∀ a ∈ s, IsPiecewiseLinear₃ B (φ a)) (l : ∀ x, ∀ a ∈ s, φ a x ≤ f x)
    (e : ∀ x, ∃ a ∈ s, f x ≤ φ a x) : IsPiecewiseLinear₃ B f := by
  obtain rfl | n := s.eq_empty_or_nonempty
  · exact IsPiecewiseLinear₃.zero.congr fun x => by simpa using e x
  · exact (IsPiecewiseLinear₃.sup' n h).congr fun x => le_antisymm (by simpa using l x) (by simpa using e x)

theorem of_least {s : Finset α} {φ : α → X → ℝ} (h : ∀ a ∈ s, IsPiecewiseLinear₃ B (φ a)) (l : ∀ x, ∀ a ∈ s, f x ≤ φ a x)
    (e : ∀ x, ∃ a ∈ s, φ a x ≤ f x) : IsPiecewiseLinear₃ B f := by
  simpa using (of_greatest (f := fun x => -f x) (fun a m => (h a m).neg) (by simpa) (by simpa)).neg

theorem comp (h : IsPiecewiseLinear₃ B f) (φ : Y → X) {C : Set (Y → ℝ)} (k : ∀ g ∈ B, IsPiecewiseLinear₃ C fun y => g (φ y)) : IsPiecewiseLinear₃ C fun y => f (φ y) := by
  induction h with
  | one => exact .one
  | of_mem m => exact k _ m
  | smul c _ h => exact h.smul c
  | add _ _ h k => exact h.add k
  | sup _ _ h k => exact h.sup k

end IsPiecewiseLinear₃
end PL

@[ext] structure Simplex (T : Type) [Fintype T] where
  val : T → ℚ
  nonneg (k) : 0 ≤ val k
  sum : ∑ k, val k = 1

namespace Simplex
variable {T α : Type} [Fintype T] [Fintype α]

instance : CoeFun (Simplex T) fun _ => T → ℚ := ⟨val⟩

attribute [simp] nonneg sum

@[simp] theorem sum_cast (b : Simplex T) : ∑ k, (b k : ℝ) = 1 := mod_cast b.sum

theorem le_one (b : Simplex T) (k) : b k ≤ 1 := b.sum ▸ single_le_sum (fun k _ => b.nonneg k) (mem_univ k)

theorem exists_ne_zero (b : Simplex T) : ∃ k, b k ≠ 0 := by have := b.sum; contrapose! this; simp [this]

@[simps] def vertex [DecidableEq T] (k : T) : Simplex T := ⟨fun l => if l = k then 1 else 0, fun _ => by positivity, by simp⟩

@[simps] def mix (c : Simplex α) (b : α → Simplex T) : Simplex T :=
  ⟨fun k => ∑ a, c a * b a k, fun k => sum_nonneg fun a _ => mul_nonneg (c.nonneg a) ((b a).nonneg k), by rw [sum_comm]; simp [← mul_sum]⟩

end Simplex

variable (J T : Type) [Fintype T]

abbrev Pos := J → Simplex T

def coords : Set (Pos J T → ℝ) := .range fun (s : J × T) p => p s.1 s.2

variable {J T}

theorem IsPiecewiseLinear₃.coord (j : J) (k : T) : IsPiecewiseLinear₃ (coords J T) fun p => p j k := .of_mem ⟨(j, k), rfl⟩

def Pos.face (p : Pos J T) : Set (J × T) := {s | p s.1 s.2 ≠ 0}

def Pos.mix {α : Type} [Fintype α] (c : Simplex α) (p : α → Pos J T) : Pos J T := fun j => c.mix (p · j)

theorem Pos.face_mix {α : Type} [Fintype α] (c : Simplex α) (p : α → Pos J T) : (mix c p).face ⊆ ⋃ a, (p a).face := fun s h => by
  obtain ⟨a, -, k⟩ := exists_ne_zero_of_sum_ne_zero h
  exact Set.mem_iUnion.2 ⟨a, right_ne_zero_of_mul k⟩

end SteinbergForms.Minors
