import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.FirstToSecond
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.Main

noncomputable section
namespace FormsAsCovers.Summit.Products.Second
open Grand.Limit Filter Products.Lat First

theorem exists_seconds {d : ℕ} [NeZero d] (c : Bounds d) {θ : ℚ≥0} (one : 1 ≤ θ) (m N : ℕ) : ∃ g : Point, g .slow = 1 ∧
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first} {K' : Rounding F.second} {w ν},
      K.IsGood c → K'.IsGood c → (∀ E, (K.both K' E).IsGood F.first c ∧ (K.both K' E).IsGood F.second c) → F.IsFull → HasLifts F θ m N w ν →
      ∃ Λ ≥ (1 : ℝ), ∀ᶠ q in atTop, 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q → ∀ e ≤ d, ∀ C, HasSeconds K K' c ν g Λ q e C := by
  obtain ⟨b, high, firsts⟩ := ((eventually_gt_atTop c.ℓ).and
    (eventually_firsts m N c (Λ := (d + 2) * ((d + 1) * c.ℓ + 2)) one (by positivity) (d + (d + 2) * c.e + c.ℓ + 1))).exists
  refine ⟨apex (c.ℓ + 1) 1 + (b + m * θ) • ray + Dir.two.by (d + (d + 2) * c.e + c.ℓ), by simp [apex, ray], ?_⟩
  intro P ι _ X H F K K' w ν good good' both full lifts
  have above := good.ℓ_eq.trans_lt (lt_add_one _)
  obtain ⟨Λ, big, h⟩ := exists_hasSeconds (b := b + m * θ) good good' both full lifts above ((good'.ℓ_eq.trans_lt high).trans_le le_self_add)
  simp only [lag, good'.ℓ_eq, good'.e_eq] at h
  exact ⟨Λ, big, (firsts F).mono fun q firsts wide e l C => h q e C wide fun _ => firsts C lifts good good' l above⟩

end FormsAsCovers.Summit.Products.Second
