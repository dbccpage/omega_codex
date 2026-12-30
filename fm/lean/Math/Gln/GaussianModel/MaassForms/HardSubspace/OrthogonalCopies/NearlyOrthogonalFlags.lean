import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations Lin.Sub
variable {L : Lin} [Ranked L] {ι S : Type}

def repeatsLast [Finite ι] (κ : Type) [Finite κ] : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub (ι × κ)) :=
  .ofScale (left κ) (fun _ _ h _ m => mem_left.2 fun k => h (mem_left.1 m k)) (by ext; simp) _ rk_left

structure Nearly [Fintype ι] (T : Letters ι) (D B ε : ℝ) (z : S → GaussianFoundations.Flag (L.Sub ι)) : Prop where
  bounded (s) : z s (-B) = ⊤ ∧ z s B = ⊥
  obeys (s) : Obeys T (z s)
  mean (s) : |(z s).mean| ≤ ε
  norm (s) : D * Fintype.card ι ≤ ‖z s‖ ^ 2
  semistable (s) (Y : L.Sub Unit) : (z s).meanOn (Y.pow ι) ≤ ε
  orthogonal {s t} : s ≠ t → -ε ≤ ((z s).map (repeats ι)).pair ((z t).map (repeatsLast ι))

end Maass.HardSubspace₂.Copies
