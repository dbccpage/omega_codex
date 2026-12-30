import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.SubquotientRules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true
open Products.Rough (convex_of convex_add convex_smul shift)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

set_option maxHeartbeats 800000 in
theorem exists_agrees (d n J : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ ⦃P ι : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃𝒰 : Ultrafilter ι⦄ ⦃H H' : ι → _⦄ ⦃𝕋 : ι → EvenSiteBaseChange Y⦄
    ⦃h e : ∀ i, Deg (H i)⦄ ⦃p c W : ∀ i, Deg (H' i)⦄ ⦃ε x : ℝ⦄ (s : ∀ i, SmallSlopeLinePolarisation (h i) (p i) N ε) (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) [∀ i, Fact (X.IsBig (H i))] [∀ i, Fact (X.line.IsBig (H' i))]
    ⦃t⦄ ⦃ρ ρ' : Ground H 𝕋 → ℝ⦄, letI R i := (s i).toCircleProduct (T i); 0 ≤ ε → x ∈ Set.Icc 0 1 → (∀ i, (IsConvex (c i).1 ∧ slopes (c i) = 0) ∧ ∀ y, (c i).1 y = (e i).1 y.1) →
    Normed X.line 𝒰 N W t p 1 → Normed X.line 𝒰 N W t (p + c) 1 → IsMeter 𝒰 n J R h p (fun i => {(W i).1}) t ρ →
    IsMeter 𝒰 n J R (h + e) (p + c) (fun i => {(W i).1}) (fun i => x • t i ∘ₗ shift (lag d • c i)) ρ' →
    (∀ᶠ i in 𝒰, ∃ δ > (0 : ℝ), δ • (H' i).1 ≤ (p i + c i).1) → Agrees 𝒰 N (lag d) h e (fun i => (R i).mid (W i)) x ε ρ ρ' :=
  (exists_rays d n J).mono fun _ main _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s T _ _ _ _ _ ε x pull a b k l eff _ _ _ _ pos u wide => main s T ε x pos pull a b k l u (eff.and wide)

end FormsAsCovers.Summit.Prime.Rays
