import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ValuesOnChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ThreeCases

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices.Frame
open Grand.Limit (IsConvex)
open FormsAsCovers.Summit.Prime.Interior
open FormsAsCovers.Summit.Products.Lat (grid)
variable {G : Given} {C : Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex} (F : C.Frame Q H) {E : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query E}
  {I : Prime.Interior.Numbers} {π : Prime.Term.TestConstants C.dim F.frame.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : F.ι → Deg H} {β : F.ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x) (t : ℚ≥0) (K : ℝ)
  (edge : Fin 2 → ℕ → C.T.P → ℝ) (lead : ℕ)

structure IsReadable : Prop where
  suit : I.Suit C.top lead
  mesh : I.Divide 𝒬.q₂
  fine : I.Divide 𝒬.M.q'
  ticks : 0 < 𝒬.M.q ∧ I.q₀ * (I.k * I.T) ∣ 𝒬.M.q ∧ π.q ∣ 𝒬.M.q
  width : t ≤ (2 * I.q₀ : ℚ≥0)⁻¹
  large : (2 * I.M + I.A + 1 + 2 * boxRowCount C.top I.N : ℕ) ≤ K
  sides : ∃ b : Deg H, b.1 = C.poles ∧ (∀ n, (∃ l, (z₁ n).1 = edge 1 l ∘ C.place 1) ∧ IsConvexUpToNegligible F.frame b (grid I.u₁ 1 0 0) (z₁ n) n) ∧
    ∀ n, (∃ l, (z₂ n).1 = edge 0 l ∘ C.place 0) ∧ IsConvexUpToNegligible F.frame b (grid I.u₂ 0 1 0) (z₂ n) n
  padded : ∃ γ : ℕ → ℝ, (∀ L, 0 < γ L) ∧ ∀ n, IsConvex (s.f.ν.1 n - γ (F.L n) • Tests.Space.polar H).1
  strict (n : F.ι) : letI L := s.f.layout; (∃ δ > (0 : ℝ), δ • H.1 ≤ (value n L.g).1) ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ (value n (I.k • L.v + L.e)).1

namespace IsReadable
variable {F s t K edge lead} (h : F.IsReadable s t K edge lead)
include h

theorem isRead {R : s.QuotientReading} {k label row} (use : s.IsAdmissibleReading R k lead label row) : F.IsRead R k t K edge lead label (s.drift R.U) row := by
  obtain ⟨⟨_, _, back, sum⟩, μ, e⟩ := And.intro use.exists_reading_decomposition use.padded
  exact ⟨h.suit, h.fine, use.reads, use.lands, use.factor, h.width, h.large, h.sides, Sited.dom_drift back sum (le_trans (Nat.cast_le.2 (by have := h.suit.large.1; omega)) h.large),
    h.padded.imp fun _ => .imp_right fun k => .of_forall fun n => Products.Rough.convex_of (convex_plus (μ.2.2 n).1 (k n)) (by rw [e]; exact add_sub_assoc ..), use.strict⟩

end IsReadable
end FormsAsCovers.Summit.Main.Choices.Frame
