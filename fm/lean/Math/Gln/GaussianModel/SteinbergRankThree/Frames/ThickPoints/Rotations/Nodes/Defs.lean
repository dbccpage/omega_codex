import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter

variable [Datum] {σ : Scale}

structure IsNode (p : Hs) (δ : Dˣ) (η : ℝ) (Ψ : σ → ((Fin 3 → Hs) → Cl) → (Fin 3 → Hs) → Cl) : Prop where
  isOper : IsOper Ψ
  formula : ∃ r : ∀ i, Jet Hs (expo η i) → Jet Hs (expo η i) → (Fin 3 → Hs) → Cl, ∀ i f z, Ψ i f z = ∑ d, ∑ e, r i d e z *
    jetOf (expo η i) (unitMat δ • p) (fun y => jetOf (expo η i) (unitMat δ • z 0) (fun y' => f ![z 0, y, y']) e) d

end SteinbergRankThree.Rotations
