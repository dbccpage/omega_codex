import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Basic

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored.Displacement

variable {L : Lin} [World L]

structure IsEquation (G : Graph L) (J₀ J : L.Div) (d : ℝ) : Prop where
  chart : Anchored.IsChart G
  bdl : Bdl G
  le_deg : -d ≤ deg (Sum.elim (fun _ => -J₀) fun _ => -J) G

structure IsTable {B α A : Type} [Fintype α] (G : B → α → A → Graph L) (S P : Set Site) (δ : ℝ) : Prop where
  countable : S.Countable ∧ P.Countable
  disjoint : Disjoint S P
  chart (b k y) : Anchored.IsChart (G b k y)
  on (b k y) : On S (G b k y)
  near : ∃ T : B → Partition L α, (∀ b, (T b).In (On P)) ∧ (∀ b k, rk (T b k) = (Fintype.card α : ℝ)⁻¹) ∧
    ∀ b b' y, dist ((T b).mix (G b · y)) ((T b').mix (G b' · y)) ≤ δ

end LanglandsGroupTheory.SubspaceFromEquations
