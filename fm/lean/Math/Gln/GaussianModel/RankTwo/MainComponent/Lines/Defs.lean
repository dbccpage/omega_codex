import Gln.GaussianModel.RankTwo.MainComponent.Defs

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Finset Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} (𝓢 : Surface K P) (𝒰 : Ultrafilter I)

def Surface.Pencil (N V : Fam K P I) (E : I → K.Sub Unit) (d : ℝ) : Prop :=
  ∀ Θ ≥ 0, ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.swap.filter, ∀ c s, Θ + d ≤ C.γ.mass s → (𝓢.grids.mean fun ω =>
    C.len ((N.times E).lat i ⊓ C.van ((N * V).ker i) ω {c} univ Θ ⊓ C.van (N.ker i) ω {c} s Θ) (C.van (N.ker i) ω {c} univ Θ)) ≤
      ε * 𝓢.w ((N.times E).familySample i).rank

structure Surface.Spans (V : Fam K P I) (S : I → Set Site) (E : I → K.Sub Unit) (n : ℝ) : Prop where
  le : E ≤ V.source
  on (i) : On (S i) (E i)
  pos (i) : 0 < rk (E i)
  rk_eq : ∀ᶠ i in 𝒰, rk (E i) = n * 𝓢.w (V.familySample i).rank

class Pencils : Prop where
  exists_pencil {N V : Fam K P I} {S a b A n w} : 𝓢.Rect 𝒰 N.familySample a b → 𝓢.Rect 𝒰 V.familySample A 0 → (∀ i, (S i).Countable) → N.IsSupportedOn S → V.IsSupportedOn Sᶜ →
    0 < n → 0 < w → n * w < A → ∃ E, 𝓢.Spans 𝒰 V Sᶜ E n ∧ 𝓢.Pencil 𝒰 N V E (a - w)

def Surface.Order (N : Fam K P I) (Y : I → K.Mod Unit) (b k m : ℝ) : Prop := ∀ (V : Fam K P I) (S E n a J), N.IsSupportedOn S → (∀ i, Lies (S i) (Y i)) →
  V.IsSupportedOn Sᶜ → 𝓢.Spans 𝒰 V Sᶜ E n → 𝓢.Rect 𝒰 (N * V).familySample a b → 𝓢.Has 𝒰 (N * V) J 0 k →
    0 ≤ m → ∀ ε > 0, ∀ᶠ i in 𝒰, ∀ᶠ C in 𝓢.grids.filter, ∃ r, 𝓢.grids.mean (C.rowLen ((N * V).ker i) (Y i ⊓ lat (E i) ⊔ J i) m r) ≤
      ((∫ σ in 0..m, (σ + b - k)⁺) + ε) * 𝓢.w ((N * V).familySample i).rank

class Diagonal : Prop where
  order {N V : Fam K P I} {S E a b A n w k θ Y J J'} {m : ℝ} : 𝓢.Rect 𝒰 (N.times E).familySample a b → 𝓢.Rect 𝒰 (N * V).familySample (a + A) b → N.IsSupportedOn S → V.IsSupportedOn Sᶜ →
    𝓢.Spans 𝒰 V Sᶜ E n → 𝓢.Pencil 𝒰 N V E (a - w) → 0 ≤ k → 0 < θ → 0 ≤ m → k - b ≤ m → a + b + 2 * (m - k) + 100 * θ ≤ w →
    𝓢.Has 𝒰 (N.times E) Y 0 k → 𝓢.Has 𝒰 (N * V) J 0 (k + θ) → 𝓢.Has 𝒰 (N * V) J' m 0 → Y ≤ J ⊔ J' →
    𝓢.Order 𝒰 (N.times E) Y b (k + θ) (m - 20 * θ)

end RankTwoForms.Component
