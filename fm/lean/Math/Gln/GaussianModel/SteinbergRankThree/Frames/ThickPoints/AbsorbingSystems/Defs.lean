import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Defs

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} [v.Pointed] (R : v.Symmetries Φ)

def HasPads : Prop := ∀ s : Finset Φ, s.Nonempty → ∃ ρ, ∀ t > 0, ∀ δ > 0, ∀ᶠ ψ in plateau G t, ∀ᶠ β in thin G,
  ∀ (n : ℕ) (A : Fin n → Ω.Sub Unit) (U : Set Site), U.Countable → (∀ i, R.field (A i) ∧ On U (A i) ∧ 0 < exc ⊤ (A i)) →
    ∃ᶠ w : ℝ in atTop, ∃ (B C : Ω.Sub Unit) (V V' : Set Site), V.Countable ∧ V'.Countable ∧ Disjoint U V ∧ Disjoint (U ∪ V) V' ∧
      R.field B ∧ R.field C ∧ On V B ∧ On V' C ∧ 0 < exc ⊤ B ∧ 0 < exc ⊤ C ∧ ∀ φ ∈ s,
        v.Has δ ((R.scaling φ).scale * w) ((R.scaling φ).app β) (sys ⊤ (R.act φ B)) ∧
        v.DegLe (sys ⊤ (R.act φ B)) (ρ * ((R.scaling φ).scale * w)) ∧ v.DegLe (sys ⊤ (R.act φ C)) (δ * ((R.scaling φ).scale * w)) ∧
          ∀ i, v.KeepsShares δ V' (R.act φ (A i ⊔ B)) (R.act φ C) fun τ => R.act φ (R.shade s ψ τ (A i ⊔ B ⊔ C))

end SteinbergRankThree.Surface.Var.Symmetries
