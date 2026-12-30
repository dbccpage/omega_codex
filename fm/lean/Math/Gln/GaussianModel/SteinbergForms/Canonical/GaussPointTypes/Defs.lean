import Gln.GaussianModel.SteinbergForms.Model.FreeComposita
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Domination
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Canonical.Types
open scoped BigOperators

variable {E F K : Lin} [Tensor E] [Tensor F] [Tensor K] [ValuedField K] {Q P Λ Γ : Type} [TopologicalSpace Q] (c : SitedFieldEmbedding E F) (coord : Λ → F.Sub Unit)

variable (K Q P) in
structure Gauss where
  emb : SitedFieldEmbedding E K
  mean : Weight P
  pos : P → Q
  val : P → Galois.Point F K
  val_const (y : P) {ι : Type} [Finite ι] (X : E.Sub ι) : val y (c X) = emb X

structure TendsGeneric (cm : Γ → Λ → E.Sub Unit) (𝒞 : Filter Γ) : Prop where
  sites (l : Λ) : ∃ T : Set Site, T.Countable ∧ ∀ γ, On T (cm γ l)
  emb {I : Type} (𝒲 : Ultrafilter I) [Unbounded (𝒲 : Filter I)] {γ : I → Γ} : Tendsto γ 𝒲 𝒞 →
    ∃ x : SitedFieldEmbedding F (FieldUltrapower 𝒲 E), (∀ {ι : Type} [Finite ι] (X : E.Sub ι), x (c X) = udiag 𝒲 E X) ∧ ∀ l, x (coord l) = ulim 𝒲 fun i => cm (γ i) l

variable {c} in
def Gauss.Imitated (𝒢 : Gauss K Q P c) (q : Q) (cm : Γ → Λ → E.Sub Unit) (𝒞 : ∀ N, Filter (Fin N → Γ)) : Prop :=
  ∀ {α : Type} [Finite α] (l : α → Λ), ∀ ε > 0, ∀ᶠ N in atTop, ∀ θ₀ > 0, ∀ᶠ γ in 𝒞 N, ∃ A ∈ 𝓝 q, ∀ θ ≥ θ₀, ∀ Y, ∀ᶠ y in 𝒢.mean.ae, 𝒢.pos y ∈ A →
    𝔼 b, |mark θ (𝒢.emb (.pi fun a => cm (γ b) (l a))) Y - mark θ (𝒢.val y (.pi fun a => coord (l a))) Y| ≤ ε

end SteinbergForms.Canonical
