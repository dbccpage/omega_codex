import Gln.GaussianModel.Ramanujan.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

def orbital (ψ : AddChar (Loc v) ℂ) (c : Loc v) (Φ : Matrix (Fin n) (Fin n) (Loc v) → ℂ) (t : Fin n → Loc v) : ℂ :=
  ∫ y : Above n ⊕ Above n → Loc v,
    Φ (move (upper fun p => pair c (y (.inl p)) (y (.inr p))).1 (diagonal t)) * ψ (-simple fun p => y (.inl p) + y (.inr p))

open Classical in
def basic (c : Loc v) (X : Matrix (Fin n) (Fin n) (Loc v)) : ℂ := if (∀ i j, ‖X i j‖ ≤ 1) ∧ ‖disc c X‖ = 1 then 1 else 0

def minors {M : Type} [CommMonoid M] (t : Fin n → M) : M := ∏ i, t i ^ (n - 1 - i.1)

structure Inert (c : Loc v) {L : Type} [Field L] [NumberField L] (w : Place L) where
  equiv : Loc w ≃+* Quad c
  integral (x) : ‖x‖ ≤ 1 ↔ ‖first (equiv x)‖ ≤ 1 ∧ ‖(equiv x).re‖ ≤ 1
  absNorm : w.asIdeal.absNorm = v.asIdeal.absNorm ^ 2

end RamanujanBound.Change
