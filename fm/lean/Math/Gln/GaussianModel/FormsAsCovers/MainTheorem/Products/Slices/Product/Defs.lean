import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.QuotientOfSpans

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} [NeZero d]

def OnGrid (q : ℕ) (p : Point → Prop) : Prop := ∀ a ≤ q, ∀ b ≤ q, p (grid q a b 0)

theorem grid_flat (q a b) : grid q a b 0 .slow = 0 := by simp [grid]

theorem grid_coarse {k : ℕ} (p : 0 < k) (q a b) : grid (k * q) (k * a) (k * b) 0 = grid q a b 0 := by
  have : (k : ℚ≥0) ≠ 0 := by positivity
  simp [grid, mul_left_comm 2 (k : ℚ≥0), mul_div_mul_left _ _ this]

def Stage.Part.spanIrregularity (I : W.Part) (q : ℕ) (g : Point) : ℝ := limUnder (hyperfilter ℕ) fun k => Stage.quotientIrregularity (grid q 1 1 1) g (approx g I k)

def Stage.Part.test (I : W.Part) (τ : ι → Transport.Test H) (q : ℕ) (g : Point) : ℝ := limUnder (hyperfilter ℕ) fun k => Stage.test τ (grid q 1 1 1) g (approx g I k)

def Margins.value (M : Margins) (t τ : ι → Transport.Test H) (g : Point) (I : W.Part) : ℝ :=
  I.test (fun n => t n ∘ₗ Rough.shift (F.one.deg n)) M.q g - M.l * I.test t M.q g + M.ε / g .slow * I.test τ M.q g

structure Family.Suits (𝒟 : Family W) (U : Setup F) (q : ℕ) : Prop where
  fine : 𝒟.IsFine
  reg : ∀ x ∈ [F.first, F.second], 𝒟.IsReg x U.C (U.D x.r)
  wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q

def Frame.gridErrorConstant (F : Frame ι X H) (q : ℕ) : ℝ := (F.cost (grid q 1 1 1) + 1) * (2 * #(F.wideBox (grid q 1 1 1)))

def Setup.gridKernelConstant (U : Setup F) (q : ℕ) : ℝ := ∑ _o ∈ F.box (grid q 1 1 1), ∑ j, |U.D (F.axis j).r 1 (grid q 1 1 1 (F.axis j).i)| * (((F.axis j).r + 2) * (|U.C 1| * (6 * (d + 1))))

end FormsAsCovers.Summit.Products.Lat
