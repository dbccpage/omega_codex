import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.LargestOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FunctionalHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open Filter Topology Robustness.Degrees Robustness.Covers
open Transport (IsAmple)
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

def IsLow (h a : Deg H) (c : ℝ) : Prop := (Cvx a ∧ Cvx (c • h - a)) ∧ a.1 ∈ Set.Icc 0 (c • h.1)

variable (H) in
abbrev Rank (𝕋 : ℕ → Summit.Near.EvenSiteBaseChange X.self) := Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ

def Likens (ι : Type) (𝒳 : Finset (ℝ × ℝ × ℝ)) (𝓑 : Set X.F) (w q : Deg H) (Z K : ℕ → Deg H) (n : ℕ → ℕ) (N M o T : ℕ) (c ε C η α : ℝ) (ω : ℝ → ℝ)
    (Good : Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Rank (X := X) H 𝕋 → Prop) : Prop :=
  ∀ᶠ γ : ℝ in 𝓝[>] 0, ∃ i, letI u := γ • FormsAsCovers.Tests.Space.polar H; letI A m := w + (n m : ℝ) • Z i + u; ∃ (am : ∀ m, IsAmple (X.self.all.rich H) (A m)) (τ : ∀ 𝕋, Rank H 𝕋),
    (∀ 𝕋, Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun m => Robustness.Values.stage (𝕋 m) (am m) (bare X.self H)) N (τ 𝕋)) ∧
    (∀ ⦃h Φ g 𝕋 ρ⦄ ⦃𝓞 : AddSubmonoid (Deg H)⦄, Good h Φ g 𝕋 ρ → IsLow h (w + u) 1 → (∀ x ≥ (0 : ℝ), x • Z i ∈ 𝓞 ∧ ∀ m, x • Φ m ∈ 𝓞) → ∃ (l : ℕ) (a b : ℕ → Deg H),
      Zigzag (𝕋 := 𝕋) (hyperfilter ℕ) 𝓞 h (fun m => Φ m + (n m : ℝ) • Z i) (n · • K l) N (lag d + 1) c ε ρ (h + Φ ·) a (τ 𝕋) A b ∧
        ∀ m, a m - T • h ∈ 𝓞 ∧ b m + o • (w + u) - (T • h + g) ∈ 𝓞) ∧
    ∀ (B) ⦃S⦄, Set.Infinite S → S ⊆ taken → ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ θ' in 𝓝[>] 0, ∃ y ≥ (0 : ℝ), ∃ 𝓛 : ι → _, (∀ l, Robustness.Compare.HasFraction S θ' (u + y • Z i) (𝓛 l)) ∧
      ∃ R, ∀ D, letI Γ : Plot ι X H := ⟨w, q, u, R, D, 𝓛, S, 𝓑⟩; Γ.IsFree (Z i) ∧ ((∀ t ∈ (Robustness.Exact.plan (d + 1)).steps, (⌊t * D⌋₊ / D : ℝ) = t) →
        ∀ (𝕋) ⦃Y : ℕ → X.F⦄, (∀ᶠ m in hyperfilter ℕ, Y m ∈ Robustness.Link.monomials X ↑((D : ℝ)⁻¹ • (n m : ℝ) • Z i)) →
          HasComparableRanks (hyperfilter ℕ) (fun m => Γ.order 𝒳 (am m) (n m • K i) (Y m)) M C η θ' B (ω B) θ α (τ 𝕋))

end FormsAsCovers.Summit.Prime.Rays
