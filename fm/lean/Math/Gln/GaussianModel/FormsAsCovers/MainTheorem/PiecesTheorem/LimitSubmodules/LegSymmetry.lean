import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericLengths

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over

variable {P F : Type} [Limit.Divisors P] [OpField F] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) (side : Bool)

def flipped (v : ℕ × ℕ) : ℕ × ℕ := cond side v.swap v

def NearSectionPair.legs : ℝ × ℝ →ₗ[ℝ] Deg H := cond side (T.deg ∘ₗ (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap) T.deg

theorem NearSectionPair.deg_flipped (v) : T.deg (whole (flipped side v)) = T.legs side (whole v) := by cases side <;> rfl
theorem NearSectionPair.deg_diag (a : ℝ) : T.deg (a, a) = T.legs side (a, a) := by cases side <;> rfl
theorem area_flipped (v) : ((flipped side v).1 * (flipped side v).2 : ℝ) = v.1 * v.2 := by cases side; exacts [rfl, mul_comm ..]
theorem le_flipped {n v} (h : (n, n) ≤ v) : (n, n) ≤ flipped side v := by cases side; exacts [h, And.symm h]

end FormsAsCovers.Summit.Prime.Yoneda
