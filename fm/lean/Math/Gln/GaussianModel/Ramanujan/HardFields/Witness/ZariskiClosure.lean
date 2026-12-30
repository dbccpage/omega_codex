import Mathlib

namespace RamanujanBound.HardFields.Witness

variable (K : Type) [Field K] {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

variable (U) in
def poly : Subalgebra K (U → K) := Algebra.adjoin K (Set.range fun l : U →ₗ[K] K => ⇑l)

def zariskiClosure₂ (T : Set U) : Set U := {x | ∀ f ∈ poly K U, (∀ y ∈ T, f y = 0) → f x = 0}

variable {K} {T T₁ T₂ : Set U} {T' : Set V} {x y : U}

theorem subset_zariskiClosure : T ⊆ zariskiClosure₂ K T := fun _ h _ _ H => H _ h

theorem linear_mem_poly (l : U →ₗ[K] K) : ⇑l ∈ poly K U := Algebra.subset_adjoin ⟨l, rfl⟩

theorem eval_mem_poly {α : Type} (l : α → U →ₗ[K] K) (f : MvPolynomial α K) : (fun x => f.eval fun a => l a x) ∈ poly K U := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact (poly K U).algebraMap_mem a
  | add f g hf hg => simp only [map_add]; exact add_mem hf hg
  | mul_X f a hf => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hf (linear_mem_poly (l a))

theorem affine_mem_zariskiClosure (g : U →ₗ[K] V) (v : V) (h : ∀ y ∈ T, g y + v ∈ zariskiClosure₂ K T') (hx : x ∈ zariskiClosure₂ K T) : g x + v ∈ zariskiClosure₂ K T' := by
  refine fun f hf H => hx (fun y => f (g y + v)) ?_ fun y hy => h y hy f hf H
  clear H
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    simp only [map_add]; exact add_mem (linear_mem_poly (l.comp g)) ((poly K U).algebraMap_mem (l v))
  | algebraMap a => exact (poly K U).algebraMap_mem a
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

theorem add_mem_zariskiClosure (h : ∀ x ∈ T₁, ∀ y ∈ T₂, x + y ∈ T) (hx : x ∈ zariskiClosure₂ K T₁) (hy : y ∈ zariskiClosure₂ K T₂) : x + y ∈ zariskiClosure₂ K T :=
  affine_mem_zariskiClosure .id y (fun x hx => add_comm y x ▸ affine_mem_zariskiClosure .id x (fun y hy => subset_zariskiClosure (add_comm x y ▸ h x hx y hy)) hy) hx

theorem mem_zariskiClosure_of_line [Infinite K] (h : ∀ t : K, t ≠ 0 → x + t • y ∈ zariskiClosure₂ K T) : x ∈ zariskiClosure₂ K T := by
  intro f hf H
  obtain ⟨P, hP⟩ : ∃ P : Polynomial K, ∀ t, f (x + t • y) = P.eval t := by
    clear H
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨l, rfl⟩ := hf; exact ⟨.C (l x) + .C (l y) * .X, by simp [mul_comm (l y)]⟩
    | algebraMap a => exact ⟨.C a, by simp⟩
    | add _ _ _ _ h h' => obtain ⟨P, h⟩ := h; obtain ⟨Q, h'⟩ := h'; exact ⟨P + Q, by simp [h, h']⟩
    | mul _ _ _ _ h h' => obtain ⟨P, h⟩ := h; obtain ⟨Q, h'⟩ := h'; exact ⟨P * Q, by simp [h, h']⟩
  obtain rfl : P = 0 :=
    P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht => (hP t).symm.trans (h t ht f hf H))
  simpa using hP 0

end RamanujanBound.HardFields.Witness
