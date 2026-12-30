import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def opsIn (Z : K.Sub Unit) : Submodule (Bop K)ᵐᵒᵖ (Bop K) := (columnsOf Z).comap (.pi fun _ => .id)

variable (T : DisjointFramings K (Fin 4)) (Z : K.Sub Unit)

structure IsPassiveFactor : Prop where
  off : On ((T 0).source.sites ∪ (T 1).source.sites ∪ (T 2).source.sites)ᶜ Z
  le : Z ≤ (T 3).source.space

def _root_.SteinbergRankThree.Lam.DisjointFramings.passive : T.label.Sub :=
  ⨅ z, ((T 3).label.sections (canonical (T 3).w) ⊓ (opsIn Z).comap (T 3).source.code).comap (T.apart.slice 3 z)

structure _root_.SteinbergRankThree.Lam.DisjointFramings.IsNode (p : Hs) (δ : Dˣ) (η : ℝ) (Φ : T.label.End) : Prop where
  commute (Y) : Commute (T.label.only Y) Φ
  passive {Z s} : IsPassiveFactor T Z → s ∈ T.passive Z → Φ s ∈ T.passive Z
  one {s} : T.label.along 1 (fun _ => unitMat δ • p) η s = 0 → Φ s = 0
  two {s} : T.label.along 2 (fun z => unitMat δ • z 0) η s = 0 → Φ s = 0
  root {y r s} : T.label.along 0 (fun _ => y) r s = 0 → T.label.along 0 (fun _ => y) r (Φ s) = 0
  graph {γ : GL (Fin 3) ℚ_[ℓ]} {r s} : T.label.along 3 (fun z => γ • z 0) r s = 0 → T.label.along 3 (fun z => γ • z 0) r (Φ s) = 0

structure TakesJets (T : Framing K) (V : Set G) (p : Hs) (t : ℝ) : Prop where
  measurable : MeasurableSet V
  out (u) : ∃ s ∈ T.label.sections (canonical T.w), T.label.jetsOn V p t s = T.label.jetsOn V p t u

end SteinbergRankThree.Rotations
