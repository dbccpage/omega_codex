import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Basic
import Gln.GaussianModel.MaassForms.RichFields.HallStatement
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Filter

variable {K F Ω : Lin} [Tensor K] [Tensor F] [Tensor Ω] {J : Type} {S P : Set Site} {ε : ℝ}

structure Spread (k : SubField Ω) (S P : Set Site) (ε : ℝ) where
  Q : Ω.Sub Unit
  map : Ω.Map Unit Unit
  density : ℝ
  ne_bot : Q ≠ ⊥
  pos : 0 < density
  on_Q : On (S ∪ P)ᶜ Q
  on_map : On Pᶜ map.graph
  sparse {Z : Ω.Sub Unit} : k Z → rk (Q ⊓ map.preimage Z) ≤ density * rk Z + ε * rk Q

def Spread.Dense {k : SubField Ω} (d : Spread k S P ε) (E : SubField Ω) (A : Ω.Sub Unit) : Prop :=
  ∃ Z, E Z ∧ 2 * exc (A ⊓ d.Q) (d.map.preimage Z) + d.density * rk Z ≤ (rk A + ε) * rk d.Q

structure FlatAmalgam (e : SitedFieldEmbedding K F) where
  (N E : Lin)
  [tensorN : Tensor N]
  [completeN : Complete N]
  [isRich_amalgam : IsRich N]
  [tensorE : Tensor E]
  [completeE : Complete E]
  [isRich_base : IsRich E]
  base : SitedFieldEmbedding K N
  left : SitedFieldEmbedding N E
  right : SitedFieldEmbedding F E
  flat : FlatExt base
  comm : left.comp base = right.comp e

attribute [instance] FlatAmalgam.tensorN FlatAmalgam.completeN FlatAmalgam.isRich_amalgam FlatAmalgam.tensorE FlatAmalgam.completeE FlatAmalgam.isRich_base

structure FlatCopy (e : SitedFieldEmbedding K F) (S P : Set Site) (A : J → F.Sub Unit) (j₀ : J) extends FlatAmalgam e where
  copy : J → N.Sub Unit
  «on» (j) : On (S ∪ P) (copy j)
  rk_eq (j) : rk (copy j) = rk (A j)
  surplus (c : ℝ) : Hall.surplus P c (copy j₀) ≤ Hall.surplus P c (A j₀)
  rises {α ι : Type} [Finite α] [Finite ι] (g : α → Equiv.Perm Site) (j : ι → J) {Z : F.Sub ((α × ι) × Unit)} :
    (Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) → On (⋃ a, g a '' S)ᶜ Z →
      rk ((pi fun p : α × ι => perm (g p.1) (A (j p.2))) ⊓ Z) ≤ rk ((pi fun p : α × ι => perm (g p.1) (left (copy (j p.2)))) ⊓ right Z)

end SteinbergRankThree.Descent
