import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open RankTwoForms (Fun)
variable {G : HaarGroup} (B : Base G)

structure Values (z : ℕ → B.P) where
  tendsto : Tendsto z atTop B.S.generic
  emb : PartialFieldEmb B.v.field (Fun B.k)
  emb_const {ι : Type} [Finite ι] (X : B.k.Sub ι) : emb (B.const X) = Fun.const _ X
  emb_K {T ψ} {Y : ℕ → B.k.Sub Unit} : T ∈ B.v.frames → (∀ n, B.const (Y n) = T.K (z n) ψ) → emb (T.K B.v.pt ψ) = ulim _ Y

structure Ruling extends B.Packings, B.Values toPackings.point where
  surf : RankTwoForms.Surf B.k
  field_iff {ι : Type} [Finite ι] {Y : (Fun B.k).Sub ι} : surf.V.field Y ↔ ∃ X, B.v.field X ∧ emb X = Y
  bdl {M A} (i) : B.V.Finite (sys M A) → Bdl ((surf.V.height i).emb (emb (M ⊓ A)))
  ht {M A} (i) : B.V.Finite (sys M A) → ht ((surf.V.height i).emb (emb (M ⊓ A))) = N (1 - i) ⬝ B.V.chern (sys M A)
  skew {Y : B.Ω.Sub Unit} {u v} (i s) : B.v.field Y → 0 < u → 0 < v →
    skewHt (Real.exp s * u) (Real.exp s * v) ((surf.V.height i).emb (emb ((flow.fn s).emb Y))) = Real.exp s * skewHt u v ((surf.V.height i).emb (emb Y))
  pad {a : Fin 2 → ℝ} {ε : ℝ} (s : Finset (Sys B.Ω × ℝ)) : (∀ i, 0 < a i) → 0 < ε → ∃ Y, ∃ η ∈ Set.Ioc 0 ε, B.V.Finite Y ∧
    ‖B.V.cls Y - ∑ i, a i • N i‖ ≤ ε ∧ ∃ᶠ p in B.V.pads η, (∃ W, Height.IsBox surf.V.height W a ε ε ∧ ∏ i, W i = (p.1 * Y).map emb.toPPoint) ∧
      ∀ q ∈ s, q.1.Over B.v.const B.v.field → 0 ≤ q.2 →
        |(p.1 * Y * q.1).hull B.v.const (q.2 * (2 * p.2)) / (2 * p.2) - surf.V.hull (q.1.map emb.toPPoint) a q.2| ≤ ε

variable {B} in
abbrev Ruling.ground (R : B.Ruling) : RankTwoForms.Ground := ⟨B.k, R.surf⟩

end SteinbergRankThree.Descent.Base
