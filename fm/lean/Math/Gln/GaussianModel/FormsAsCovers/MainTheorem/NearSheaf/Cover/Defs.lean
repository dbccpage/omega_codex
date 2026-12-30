import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs

namespace FormsAsCovers.Summit.Near

open Grand FormsAsCovers.Graph FormsAsCovers.Close Filter NumberField Real
open Grand.Limit (Divisors)
open GaussianFoundations.Ideles (Place DegOne)

variable {Y : GaussianFoundations.Flow} {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Fr : DegOne (Fld n) → Y} {c : P → Chain n}
  (G : Summit.Cover.Graphs Fr c)

variable (c) in
def IsDeep (k : ℝ) (𝔭 : Place (Fld n)) (p : P) (t : ℝ) : Prop := 0 < Summit.Cover.leg c 𝔭 p ∧ |t| ≤ 1 / 10 ∧ k * Summit.Cover.leg c 𝔭 p < graph (c p) t

def Squeezes (s : Finset (Place (Fld n))) (D : P → ℝ) (Q : Y → Place (Fld n) → ℝ → Prop) : Prop :=
  ∀ δ > (0 : ℝ), ∃ (ι : Type) (_ : Fintype ι) (σ : ι → Y) (W : ι → P → ℝ), ∃ k > 0, (∀ i, |Y.pos (σ i)| ≤ 1 ∧ W i ∈ (Period.total P).Div) ∧ ∀ 𝔭 ∈ s,
    (∀ p t, IsDeep c k 𝔭 p t → ∃ i, graph (c p) t ≤ W i p) ∧ ∀ i, ∃ J ∈ G.fibres 𝔭, ∃ J' ∈ G.fibres 𝔭, |J'.2 - J.2| ≤ δ ∧ Q (σ i) 𝔭 J.2 ∧
      ∀ p t, IsDeep c k 𝔭 p t → k * Summit.Cover.leg c 𝔭 p < W i p → J.1 p ≤ D p ∧ D p ≤ J'.1 p

def HasNodes (θ : Y → ℝ) : Prop := ∃ C : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ s, Squeezes G s (G.order · (Y.shift (Y.real L) θ)) fun σ 𝔭 a =>
  |a| ≤ C * exp (-L) * step 𝔭 ∧ ∀ v : DegOne (Fld n), v.1 = 𝔭 → |step 𝔭 - L| ≤ 1 / 5 →
    |a - fdeg n * exp (-Y.pos σ) * (Close.weight v * classMean (fun y => Y.shift (Y.real L) θ (y * σ)) (Fr v))| ≤ ε * Close.weight v

end FormsAsCovers.Summit.Near
