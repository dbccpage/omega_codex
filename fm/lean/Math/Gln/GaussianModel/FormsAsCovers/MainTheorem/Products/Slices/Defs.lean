import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.TightSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.Defs

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F}

structure Family.HasSmallQuotientKernels (𝒟 : Family W) (g : Point) (q : ℕ) (I : W.Part) (e e' : ℝ) : Prop where
  isDef : 𝒟.Def g I
  first : ∀ b ≤ q, 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) I) ⊤ e
  second : ∀ a ≤ q, 𝒟.kernel (g + grid q a 0 0) (Dir.two.by 1) (𝒟.span (grid q a 0 0) I) ⊤ ≤ e'

structure Deform.Ready (Δ : Deform F) (𝒟 : Family W) [Δ.Fits 𝒟] (g : Point) (q : ℕ) (M l κ : ℝ) (A B : W.Part) (m e : ℝ) : Prop where
  one_le : 1 ≤ M
  left : 𝒟.HasSmallQuotientKernels g q A (e / M) e
  right : 𝒟.HasSmallQuotientKernels g q B (e / M) e
  size : ∀ a ≤ q, ∀ b ≤ 2 * q, exc (g + grid q a b 0) (𝒟.span (grid q a b 0) B) (𝒟.span (grid q a b 0) A) ≤ m
  sum : Tight (L := Δ.At 𝒟 g) (Weight.both ⟨M, 0, M * l, zero_le_one.trans one_le, le_rfl⟩ κ) ⟨A, left.isDef⟩ ⟨B, right.isDef⟩ e
  rows : ∀ b ≤ 2 * q, Δ.IsTight 𝒟 l (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) A) (𝒟.span (grid q 0 b 0) B) (e / M)

end FormsAsCovers.Summit.Products.Lat
