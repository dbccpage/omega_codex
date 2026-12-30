import Gln.GaussianModel.SteinbergForms.FilledFibre.ToricVertices
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Basic

noncomputable section

namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K]

variable (n) in
def pole : Fin 2 → Fin n := ![0, ⊤]

variable (n) in
abbrev Wall.pole (k : Fin 2) : Wall n := .coord k (Filling.pole n k)

variable (n) in
def Divisor.poles : (Fin 2 → ℝ) →ₗ[ℝ] Divisor n := ∑ k, Finsupp.lsingle (Wall.pole n k) ∘ₗ .proj k

theorem Divisor.poles_apply (w) : poles n w = ∑ k, .single (.pole n k) (w k) := by simp [poles]

@[simp] theorem Divisor.deg_poles (w) : deg (poles n w) = w := by
  ext k; fin_cases k <;> simp [poles_apply]

namespace Frames
variable (Y : Frames n K)

def atFlag (D : Divisor n) (δ : Fin 2 → ℝ) (b : SL(n, ℚ_[ℓ])) : K.Sub (Fin (Y.dim D)) :=
  Finset.univ.sup fun k => ({pole n k}ᶜ : Finset _).sup fun i => Y.part D (.single (b • .coord k i) (δ k))

def Clear (S : Finset SL(n, ℚ_[ℓ])) (w δ : Fin 2 → ℝ) : Prop := S.inf (Y.atFlag (.poles n w) δ) = ⊥

end Frames

namespace Fibre.Toric
variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)

def Flags : Prop := ∀ w, ∀ a ∈ Y.forms (.poles n w), ∀ ε > (0 : ℝ), ∃ b : SL(n, ℚ_[ℓ]), (∀ k, b • Wall.pole n k = .pole n k) ∧
  ∀ᶠ j : ℝ in atTop, ∀ r, 0 ≤ r → (∀ k, r k (pole n k) = 0) → ‖r‖ ≤ j → Y.gauss.rank a - ε ≤ (T.vertex b r).length (ε * j) (ε * j + 1) a

def RemezUnitEstimate : Prop := ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ c, Y.Integral (.std n fun _ => η) c → 1 - η ≤ Y.gauss.length 0 1 c →
  ∃ b, ∀ r, 0 ≤ r → (∀ k, r k 0 = 0) →
    1 - ε ≤ (T.vertex b r).length 0 1 c ∧ ∀ k, ∀ᶠ y in (T.vertex b r).mean.full, Y.ord y (.coord k 0) = 0

end Fibre.Toric
end SteinbergForms.Filling
