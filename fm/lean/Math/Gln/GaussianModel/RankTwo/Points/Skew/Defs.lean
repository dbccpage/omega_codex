import Gln.GaussianModel.RankTwo.Points.Values.Symmetry
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.CommutationWithReduction
import Gln.GaussianModel.RankTwo.Points.Skew.RigidFamilies

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField Component

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {P ι : Type} [Finite ι]

def _root_.RankTwoForms.Component.Grids.Still {w : Weight P} (G : Grids K w) (A : P → K.Sub Unit) (Θ δ : ℝ) : Prop :=
  ∀ᶠ C in G.filter, ∀ r c c', (G.mean fun ω => distMod Θ (A (C.pt ω r c)) (A (C.pt ω r c'))) ≤ δ

variable (S f) in
abbrev nearEmb (r : ℝ) : SitedFieldEmbedding S.const.lin K := f.comp (Symmetry.act S (.of 1 r)).const

namespace Sample
variable (Q : Sample S f) {w : Weight Q.P} (γ : Weight Q.P) (G : Grids K w)

def Irreducible : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : (Fun K).Sub ι⦄ ⦃B⦄, Q.Values γ X B → Rigid γ B

abbrev near (r : ℝ) : Sample S (nearEmb S f r) := Q.twist (.act S (.of 1 r))

def KeepsRanks : Prop := ∀ ⦃α ι κ : Type⦄ [Finite α] [Finite ι] [Finite κ] ⦃n⦄ (p : α → Perm Site) (x : α → Fin n × Member) (C : S.const.lin.Sub ι) (φ : Mat _ κ),
  Tendsto (fun r => γ.pow n fun z => red.testLoss φ ((blockOf ((Q.near r).joint z) p x).prod (nearEmb S f r C))) atTop (𝓝 0)

def KeepsHulls : Prop := ∀ ⦃Z : Sys Ω⦄, Z.Over S.const ⊤ → ∀ Λ ≥ 0, ∀ ε > 0, ∀ᶠ r in atTop, ∀ Y, (Q.near r).Evaluates γ (sysOver S (nearEmb S f r) Z) Y →
  Z.rank * (Z.hull S.const Λ - ε) ≤ (Y.map red).hull γ Λ

def KeepsShares : Prop := ∀ ⦃C : Ω.Sub Unit⦄, S.const C → ∀ X, ∀ ε > 0, ∀ᶠ r in atTop, ∀ B, (Q.near r).Values γ (fnOver S (nearEmb S f r) X) B →
  exc C X - ε ≤ γ.share (fun z => red (B z)) (red (nearEmb S f r (S.const.toLin C)))

def StillRows : Prop := ∀ m, ∀ Θ > 0, ∀ δ > 0, ∀ᶠ r in atTop, G.Still ((Q.near r).value · m) Θ δ

variable {γ G} in
def Maximum (Γ : G.Gauss γ) : Prop := ∀ s (B Θ : ℝ), ∀ ε > 0, ∀ᶠ r in atTop, ∀ (X : Samp K Q.P) (b : ℝ), (∀ z, X.rank z = w X.rank) → G.RowBound X b →
  Γ.Sees (X * (Q.near r).plain s) B → ∀ N A [HasLim A], (∀ z, A z ≤ N) → sampledSystem₂ N A = X * (Q.near r).plain s → ∀ θ ∈ Set.Ioc 0 Θ, ∀ Y ≤ lat N,
    (w fun z => len Y (ValuedField.twist θ (lat N) ⊔ sub (A z))) ≤ (γ fun z => len Y (ValuedField.twist θ (lat N) ⊔ sub (A z))) + w.share A N * (b + θ * ε)

end Sample
end RankTwoForms.Points
