import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.LevelHomomorphisms

noncomputable section

open Function FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

variable {P : Points} {A B R : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup R]
  [Finite R]

def miss (β : P.Pairing) (ι : A →+ B) (x : P.Point (B × R)) (l : P.Point (A × R)) (θ : R → R) : ℝ :=
  Real.log (Nat.card R) - agreement β ι x l θ

structure IsSound (e C rank : ℝ) (mul : ℂ → R → R) (ι : A →+ B) (x : P.Point (B × R)) (l : P.Point (A × R)) : Prop where
  vector : ∀ (β : P.Pairing) [β.IsLocal], -e ≤ vectorPole β ι x
  form : ∀ (β : P.Pairing) [β.IsLocal], -e ≤ formPole β l
  le_miss : ∀ (β : P.Pairing) [β.IsLocal] {s : A →+ A} {b}, Bijective s → ‖b‖ ≤ C →
    -(vectorPole β ι x + e) ≤ miss β (ι.comp s) x l (mul b)
  le_add : ∀ (β : P.Pairing) [β.IsLocal] {s : A →+ A} {b b'}, Bijective s → ‖b‖ ≤ C → ‖b'‖ ≤ C → C⁻¹ ≤ ‖b - b'‖ →
    rank - (2 * vectorPole β ι x + formPole β l + e) ≤ miss β (ι.comp s) x l (mul b) + miss β (ι.comp s) x l (mul b')

abbrev seedMul (B : Boxes.Base) (w : NumberField.InfinitePlace B.E) (t : ℕ) (b : ℂ) : B.Digits t → B.Digits t :=
  B.mul (Pi.single w b) t t

end FontaineMazurTheory.Fine
