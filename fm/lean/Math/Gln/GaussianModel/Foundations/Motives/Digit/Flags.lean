import Gln.GaussianModel.Foundations.Motives.Digit.Variables

noncomputable section
namespace GaussianFoundations.Motives
open Filter GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n u : ℕ} [Fact (1 < ℓ)] {I J α : Type} (R : Readings L ℓ I)

namespace Digit

def midList : {n : ℕ} → ((Fin n → Bool) → L.SubspaceFlag) → L.SubspaceFlag
  | 0, f => f Fin.elim0
  | _ + 1, f => mid (midList fun i => f (Fin.cons true i)) (midList fun i => f (Fin.cons false i))

def held [Fintype J] (φ : J × Fin u ↪ I) : Finset I := .map φ .univ

def number (φ : J × Fin u ↪ I) (j : J) (ω : I → Fin ℓ) : ZMod (ℓ ^ u) := (finFunctionFinEquiv fun a => ω (φ (j, a)) : ℕ)

def offset (φ : J × Fin u ↪ I) (j : J) (ω : I → Fin ℓ) : UnitAddCircle := ZMod.toAddCircle (number φ j ω)

def seen (k : (I → Fin ℓ) → α) (z : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag := R.flag fun ω => (k ω, lead ℓ (z ω))

def listed (T : Finset I) (φ : (Fin n → Bool) × Fin u ↪ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag :=
  midList fun i => seen R T.restrict (x + offset φ i)

def cut (φ : (Fin n → Bool) × Fin u ↪ I) (x : (I → Fin ℓ) → UnitAddCircle) : L.SubspaceFlag := listed R (held φ) φ x + R.q (-ones (held φ))

end Digit

variable {R} in
def Lead.IsPrinted (M : Lead R) : Prop := ∀ x (S : Finset I), IsVariable x → DependsOn x S → ∀ ε > 0, ∀ᶠ a : ℕ × ℕ in atTop,
  ∀ φ : (Fin a.1 → Bool) × Fin a.2 ↪ I, Disjoint S (Digit.held φ) → d2 (Digit.cut R φ x) (M.c x) ≤ ε

end GaussianFoundations.Motives
