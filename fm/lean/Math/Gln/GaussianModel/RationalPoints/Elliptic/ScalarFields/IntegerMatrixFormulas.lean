import Gln.GaussianModel.Foundations.Classes.Metric
import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub
variable {L L' : Lin} {ι : Type} [Finite ι]

inductive IntTerm : ∀ (ι : Type) [Finite ι], Type 1
  | var : IntTerm (Fin 4)
  | bot {ι : Type} [Finite ι] : IntTerm ι
  | inf {ι : Type} [Finite ι] : IntTerm ι → IntTerm ι → IntTerm ι
  | map {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → IntTerm ι → IntTerm κ
  | comap {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → IntTerm κ → IntTerm ι

namespace IntTerm

@[simp] def eval (X : L.Sub (Fin 4)) : ∀ {ι : Type} [Finite ι], IntTerm ι → L.Sub ι
  | _, _, var => X
  | _, _, @bot _ _ => ⊥
  | _, _, @inf _ _ s t => s.eval X ⊓ t.eval X
  | _, _, @map _ _ _ _ f t => (t.eval X).map f
  | _, _, @comap _ _ _ _ f t => (t.eval X).comap f

@[simp] theorem map_eval (φ : Hom L L') (t : IntTerm ι) (X : L.Sub (Fin 4)) : φ (t.eval X) = t.eval (φ X) := by
  induction t <;> simp [*]

theorem mem (t : IntTerm ι) (K : Class L) {X : L.Sub (Fin 4)} (h : K X) : K (t.eval X) := by
  induction t <;> rw [eval] <;> in_class

theorem exists_exc_eval_le_mul (t : IntTerm ι) : ∃ C : ℕ, ∀ (L : Lin) [Ranked L] (X Y : L.Sub (Fin 4)), exc (t.eval X) (t.eval Y) ≤ C * exc X Y := by
  induction t with
  | var => exact ⟨1, by simp⟩
  | bot => exact ⟨0, by simp⟩
  | inf s t hs ht =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hs ht
    exact ⟨a + b, fun L _ X Y => (excess_inf_inf ..).trans (by simpa [add_mul] using add_le_add (ha L X Y) (hb L X Y))⟩
  | map f t h => exact h.imp fun C h L _ X Y => (excess_map_le₃ ..).trans (h L X Y)
  | comap f t h => exact h.imp fun C h L _ X Y => (excess_comap_le₄ ..).trans (h L X Y)

@[fun_prop] theorem continuous [Ranked L] (t : IntTerm ι) : Continuous fun X : L.Sub (Fin 4) => t.eval X := by
  obtain ⟨C, h⟩ := t.exists_exc_eval_le_mul
  exact (LipschitzWith.of_dist_le_mul (K := C) fun X Y => by simpa [dist_eq_excess_add_excess, mul_add] using add_le_add (h L X Y) (h L Y X)).continuous

end IntTerm

structure IntRule where
  ι : Type
  [finite : Finite ι]
  lhs : IntTerm ι
  rhs : IntTerm ι

attribute [instance] IntRule.finite

def IntRule.Holds (r : IntRule) (X : L.Sub (Fin 4)) : Prop := r.lhs.eval X ≤ r.rhs.eval X

end GaussianFoundations.Points
