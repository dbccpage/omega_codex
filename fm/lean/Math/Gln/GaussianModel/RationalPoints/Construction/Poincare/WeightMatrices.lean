import Gln.GaussianModel.RationalPoints.Construction.Poincare.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open Herm ComplexConjugate
variable {k : Type} [Field k] [Ground k]

abbrev Four := Fin 2 × Fin 2
abbrev Gram := Matrix (Fin 2) (Fin 2) ℂ

def weight (ξ : Fin 2 → ℝ) (m : Gram) : Herm Four →+ ℝ :=
  .mk' (fun N => (∑ j : Four, ∑ l : Four, ξ j.1 * ξ l.1 * (N j l : ℂ) * m j.2 l.2).re) fun _ _ => by
    simp only [Herm.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

abbrev slope (i : Fin 2) := weight (Pi.single i 1)

@[fun_prop] theorem continuous_weight (ξ N) : Continuous fun m => weight ξ m N := by simp only [weight, AddMonoidHom.mk'_apply]; fun_prop
@[fun_prop] theorem continuous_rowHeight (a : Fin 2 → GaussianInt) : Continuous (rowHeight a) := by unfold rowHeight; fun_prop

def onAxis (i : Fin 2) (a : Fin 2 → GaussianInt) (j : Four) : GaussianInt := if j.1 = i then a j.2 else 0

theorem row_onAxis (i a) (p : Four → M k) : M.row (onAxis i a) p = M.row a fun j => p (i, j) := by
  fin_cases i <;> simp [M.row, onAxis, Fintype.sum_prod_type]

theorem onAxis_smul (i a) (c : GaussianInt) : onAxis i (c • a) = c • onAxis i a := by ext1; simp [onAxis]
theorem onAxis_single (i j) : onAxis i (Pi.single j 1) = Pi.single (i, j) 1 := by ext1 ⟨_, _⟩; simp [onAxis, Pi.single_apply, ite_and]

theorem slope_square (i i' a m) : slope i m (square (onAxis i' a)) = if i' = i then rowHeight a m else 0 := by
  simp only [weight, AddMonoidHom.mk'_apply, rowHeight, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases i' <;> simp [onAxis, -Complex.add_re, -Complex.mul_re]

@[simp] theorem rowHeight_single (j) (m : Gram) : rowHeight (Pi.single j 1) m = (m j j).re := by fin_cases j <;> simp [rowHeight]

theorem diag_four (d : Four → ℤ) : diag d = ∑ i, ∑ j, d (i, j) • square (onAxis i (Pi.single j 1)) := by
  simp only [diag_eq, Fintype.sum_prod_type, onAxis_single]

theorem slope_diag (i d m) : slope i m (diag d) = ∑ j, d (i, j) * (m j j).re := by
  simp only [diag_four, map_sum, map_zsmul, slope_square]; fin_cases i <;> simp

def stretch (c : Fin 2 → ℕ) : Herm Four →+ Herm Four := pull fun b => Pi.single b (c b.2)

@[simp] theorem stretch_apply (c N j l) : stretch c N j l = c j.2 * c l.2 * N j l := by
  simp [stretch, pull_apply, Pi.single_apply, apply_ite star]; ring

theorem stretch_const (n : ℕ) (N) : stretch (fun _ => n) N = n ^ 2 • N := ext' fun j l => by simp [sq]

theorem row_stretch (c : Fin 2 → ℕ) (p : Four → M k) (b : Four) : c b.2 • p b = M.row (Pi.single b (c b.2 : GaussianInt)) p := by
  simp [M.row, Pi.single_apply, Nat.cast_smul_eq_nsmul]

theorem pull_nsmul (n : ℕ) (N : Herm Four) : Vect.pull (fun (p : Four → M k) j => n • p j) (by fun_prop) (Vect.L k N) = Vect.L k (n ^ 2 • N) :=
  (Vect.pull_L _ _ (row_stretch fun _ => n) N).trans (congrArg _ (stretch_const n N))

end GaussianFoundations.Points.Construction.Poincare
