import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.NeighbourCount

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField GaussianFoundations.Ideles Constant
variable {a b : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E}

open Whittaker RamanujanBound.Lat in
theorem atOne_levi {f : GL (Fin (a + b)) (Loc v) → ℂ} (s : Spherical (v.adicCompletionIntegers E) f) (inv : ∀ x g, f (radical x * g) = f g) (j : ℕ) :
    atOne (v.adicCompletionIntegers E) (gen (a + b) j) 0 f = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
      atOne (v.adicCompletionIntegers E) (gen a p.1) 0 fun x : GL _ (Loc v) => atOne (v.adicCompletionIntegers E) (gen b p.2) 0 fun y : GL _ (Loc v) =>
        ((√(‖x.1.det‖ ^ b / ‖y.1.det‖ ^ a))⁻¹ : ℝ) * f (levi (x, y)) := by
  have : (fun L : Cusp.LatAt (a + b) v => f L.rep) = fun L => f (levi ((part L).rep, (quot L).rep)) := funext fun L => by
    obtain ⟨x, e⟩ := exists_radical (L := L) (m := ((part L).rep, (quot L).rep)) rep_smul.symm rep_smul.symm
    rw [← inv x (levi _), ← s.rep (_ * _), mul_smul, e]
  simp only [atOne_apply, act_gen, neg_zero, scale_zero, this, Complex.ofReal_inv, sqrt_modulus, rep_smul]
  exact step_split (fun A B => f (levi (A.rep, B.rep))) j

end RamanujanBound.Change
