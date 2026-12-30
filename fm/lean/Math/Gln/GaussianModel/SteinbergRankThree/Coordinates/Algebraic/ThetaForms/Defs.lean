import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def growing (L : Jets K Hs) (k : ℝ) : L.Sub where
  carrier := {s | ∃ b, ∀ R : ℕ, L.Bdd R (b + k * R) s}
  zero_mem' := ⟨0, fun _ => .zero⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a ⊔ b, fun R => ((p R).mono le_rfl (by simp)).add ((q R).mono le_rfl (by simp))⟩
  smul_mem' a _ := fun ⟨b, p⟩ =>
    let ⟨u, l⟩ := ((tendsto_rpow_atTop_of_base_gt_one (ℓ : ℝ) (mod_cast one_lt_ell)).eventually_ge_atTop ‖a.unop‖).exists
    ⟨b + u, fun R => ((p R).mul_right l).mono le_rfl (by linarith)⟩

structure Slice (L : Cuts K Hs G) (M : Lam.Label K AffineLeaf Aff AffineTransversal) (S : Set Site) (Z₀ Z₁ : Set G) (A A' : Addr → ℝ) (w₀ k : ℝ) where
  map : M.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun
  const : Bop K
  on_const : const.On Sᶜ
  rank_le : L.unit * volume.real Z₀ * const.rank ≤ M.unit * volume.real Z₁ * mass A / density
  only_map (t) : L.only Z₀ (map t) = map t
  const_map (t) : L.left const (map t) = map t
  map_left {y} : Avoids M.toCuts y → ∀ t, map (M.left y t) = L.left y (map t)
  eq_zero {z η t} : t ∈ cell M.toCuts Z₁ z η A → L.app (fun i => taylorPoly (expo η i) z) (map t) = 0
  mem_cell {z η t} : L.app (fun i => taylorPoly (expo η i) z) (map t) = 0 → t ∈ cell M.toCuts Z₁ z η A'
  grows {w t} : t ∈ thetas M w₀ w → map t ∈ growing L.toJets k

end SteinbergRankThree.Coordinates.Theta
