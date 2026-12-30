import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.SmallFibres
import Gln.GaussianModel.SteinbergForms.Theta.Types
import Gln.GaussianModel.SteinbergForms.Sheets.ValuedExtensions

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree
open SteinbergRankThree.Constants (Enlargement)
open SteinbergForms.Theta (Family)

variable [SteinbergRankThree.Datum] {L k E K : Lin} [World L] [Tensor k] [Complete k] [Tensor E] {Θ : GaussianFoundations.Integers.Theta L} {Z Z' : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦}
  {e : Maass.PPoint N.field K} {φ : Z} (s : Sheet N e φ 𝒦) {Λ A : Type}

structure Sheet.Below (_ : Sheet N e φ 𝒦) (𝓔 : Enlargement M k E) where
  pos : Z.pos φ = Real.log ℓ
  f : Z' →ₜ* Z
  restricts : Maass.Legs.Restricts M N f
  j : SitedFieldEmbedding k K
  ξ : PartialFieldEmb M.field k
  point : 𝓔.Over ξ
  first ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ : N.field X → e X = j (ξ X)

variable {s} in
structure Sheet.Below.Branch {𝓔 : Enlargement M k E} (B : s.Below 𝓔) (F : Fibre P) where
  V : WeakValuedExtension P.V.K
  emb : SitedFieldEmbedding E V.Ω
  const {ι : Type} [Finite ι] (Y : k.Sub ι) : emb (𝓔.const Y) = V.emb (P.diag (B.j Y))
  old {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → emb (𝓔.old X) = V.emb (s.leg F X)

structure Sheet.Follows (ρ : Λ → Λ) (c : Λ → Family K A) (x : ∀ ⦃P : Power K 𝒦⦄, Fibre P → Λ → Family P.V.K A) : Prop where
  tendsto {P : Power K 𝒦} (F : Fibre P) (T : SteinbergForms.Theta.Test K Λ A) {ι : Fin T.m → Type} [∀ a, Finite (ι a)] (m : ∀ a, GaussianFoundations.Mat (ι a) Unit) (Y : ∀ a, K.Sub (ι a))
    {X : ∀ a, L.Sub (ι a)} : (∀ a, N.field (X a)) → Tendsto (fun n => (T.config (c ∘ ρ^[n])).count fun a => (Y a ⊓ e (N.act (φ ^ n) (X a))).map (m a)) atTop
      (𝓝 ((T.config (x F)).count fun a => (P.diag (Y a) ⊓ s.leg F (X a)).map (m a)))
  near (T : SteinbergForms.Theta.Test K Λ A) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Y, ∃ θ > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M →
    ∀ (V : WeakValuedExtension P.V.K) Y', ((T.config (x F ∘ ρ^[n])).map V.emb).count Y' ≤ (T.config (c ∘ ρ^[n])).count Y + ∑ a, distMod θ (Y' a) (V.emb (P.diag (Y a))) + ε

end SteinbergForms.Sheets
