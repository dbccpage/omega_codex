import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.StepHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.ApproximateComplements

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Finset Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F}

structure Stairs (𝒟 : Family W) (g : Point) (f : ℚ≥0) (R : ℕ) where
  (A Z : W.Part)
  left : 𝒟.Def g A
  right : 𝒟.Def g Z
  le : A ≤ Z

structure Deform.IsTight [NeZero d] (Δ : Deform F) (𝒟 : Family W) (l : ℝ) (g : Point) (I J : W.Part) (e : ℝ) : Prop where
  least ⦃N : W.Part⦄ : 𝒟.Def g N → I ≤ N → N ≤ J → l * exc g N I ≤ Δ.φ 𝒟 g N - Δ.φ 𝒟 g I + e
  top : Δ.φ 𝒟 g J - Δ.φ 𝒟 g I ≤ l * exc g J I + e

namespace Stairs

variable {𝒟 : Family W} {g : Point} {f : ℚ≥0} {R : ℕ} (S : Stairs 𝒟 g f R)

def copy {W' : Stage F} {𝒟' : Family W'} (t : Transfer 𝒟 𝒟') : Stairs 𝒟' g f R := ⟨_, _, t.isDef S.left, t.isDef S.right, t.mono g S.le⟩

def step (z : W.Scalar (Dir.fast.by f)) (o : Point) (n : ℕ) : W.Part :=
  z.endo.map^[R - n] (𝒟.span (Dir.fast.by (n * f) + o) S.Z) ⊔ 𝒟.span (Dir.fast.by (R * f) + o) S.A

def chain (z : W.Scalar (Dir.fast.by f)) (o : Point) (n : ℕ) : W.Part := if n ≤ R then S.step z o n else ⊤

structure Covered (p : Presented W) (q : ℕ) (τ : ℝ) where
  corner : Point
  eq : corner + p.e none = g
  has : p.Has corner
  near : ∀ n ≤ R + 3, ∀ a ≤ 2 * q, ∀ b ≤ 2 * q, letI t := Dir.fast.by (n * f) + grid q a b 0
    gap (g + t) (principal ((p.u none).push ⊤) ⊔ 𝒟.span t S.A) (𝒟.span t S.Z) ≤ τ ∧ gap (g + t) (principal p.base ⊔ 𝒟.bot) (𝒟.span t S.A) ≤ τ ∧
      gap (corner + t) (principal p.ker) ((p.u none).comap (𝒟.span t S.A)) ≤ τ

structure IsRegular (z : W.Scalar (Dir.fast.by f)) (q : ℕ) (m e τ : ℝ) : Prop where
  size : ∀ a ≤ q, ∀ b ≤ 2 * q, letI t := Dir.fast.by (R * f) + grid q a b 0; exc (g + t) (𝒟.span t S.Z) (𝒟.span t S.A) ≤ m
  into : ∀ n ≤ R + 2, ∀ a ≤ q, ∀ b ≤ 2 * q, letI t (n : ℕ) := Dir.fast.by (n * f) + grid q a b 0
    exc (g + t n) (𝒟.span (t n) S.Z ⊓ z.endo.comap (𝒟.span (t (n + 1)) S.A)) (𝒟.span (t n) S.A) ≤ τ
  first : ∀ a ≤ q, ∀ b ≤ q, letI t := Dir.fast.by f + grid q a b 0; exc (g + t) (𝒟.span t S.Z) (z.endo.map (𝒟.span (grid q a b 0) S.Z) ⊔ 𝒟.span t S.A) ≤ e
  lasts : ∀ b ≤ q, letI o := grid q 0 b 0; ∃ u : ℕ → ℝ, ∑ n ∈ range (R + 1), u n ≤ e ∧
    ∀ n ≤ R, 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + (Dir.fast.by (R * f) + o)) (S.chain z o n) (S.chain z o (n + 1)) (u n)
  second : ∀ a ≤ q, letI o := grid q a 0 0
    ∑ n ∈ range (R + 1), 𝒟.kernel (g + (Dir.fast.by (R * f) + o)) (Dir.two.by 1) (S.chain z o n) (S.chain z o (n + 1)) ≤ e

def IsTight [NeZero d] (Δ : Deform F) (l : ℝ) (z : W.Scalar (Dir.fast.by f)) (q : ℕ) (e : ℝ) : Prop := ∀ b ≤ q, letI o := grid q 0 b 0
  ∃ u : ℕ → ℝ, ∑ n ∈ range R, u n ≤ e ∧ ∀ n < R, Δ.IsTight 𝒟 l (g + (Dir.fast.by (R * f) + o)) (S.step z o n) (S.step z o (n + 1)) (u n)

end Stairs

end FormsAsCovers.Summit.Products.Lat
