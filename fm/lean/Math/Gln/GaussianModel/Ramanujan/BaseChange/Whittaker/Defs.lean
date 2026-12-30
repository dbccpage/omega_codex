import Gln.GaussianModel.Ramanujan.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField GaussianFoundations.Ideles
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

structure IsWhittaker (ψ : AddChar (Loc v) ℂ) (W : GL (Fin n) (Loc v) → ℂ) : Prop where
  left (y g) : W (upper y * g) = ψ (simple y) * W g
  spherical : Spherical (v.adicCompletionIntegers E) W

def Deep (ε : ℝ) (t : Fin n → (Loc v)ˣ) : Prop := ∀ i j, i < j → ‖(t i).1‖ ≤ ε * ‖(t j).1‖

structure IsSingular (ψ : AddChar (Loc v) ℂ) (B : (GL (Fin n) (Loc v) → ℂ) → ℂ) : Prop where
  add {f f'} : IsStep f → IsStep f' → B (f + f') = B f + B f'
  smul {f} (z : ℂ) : IsStep f → B (z • f) = z * B f
  left {f} (y) : IsStep f → B (fun x => f (upper y * x)) = ψ (simple y) * B f
  right {f} (y) : IsStep f → B (fun x => f (x * upper y)) = ψ (simple y) * B f
  cell {f} : IsStep f → OnCell f → B f = 0

end RamanujanBound.Change
