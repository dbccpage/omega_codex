import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear
import Gln.Reciprocity.FontaineMazur.Traces.Pairing

noncomputable section

open Finset CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace Matrix

namespace FontaineMazurTheory.Witt

variable {m n m' n' R : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [CommRing R] {N : ℕ} [NeZero N] {P : Points}

def FreeRows (M : Matrix m n R) : Prop := ∀ c, c ᵥ* M = 0 → c = 0

variable (N) in
@[simps!] def onResidues (T : Matrix n' n ℤ) : (n → ZMod N) →+ n' → ZMod N :=
  .mk' (fun v i => ∑ j, T i j * v j) fun _ _ => by ext; simp [mul_add, sum_add_distrib]

variable (P N R) in
structure Stacks where
  point : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n R → P.Point (n → ZMod N)
  mass_eq : ∀ {m n : Type} [Fintype m] [Fintype n] {M : Matrix m n R}, FreeRows M →
    P.mass (point M) = Fintype.card m * Real.log N
  norm_sq : ∀ {m n : Type} [Fintype m] [Fintype n] {M : Matrix m n R}, FreeRows M →
    ‖point M‖ ^ 2 = Fintype.card m * Real.log N
  shearDist_le : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] {M : Matrix m n R}
    {M' : Matrix m' n' R} (T : Matrix n' n ℤ) (C : Matrix m' m R), FreeRows M → FreeRows M' →
    M' * T.map (Int.cast : ℤ → R) = C * M →
    P.shearDist (onResidues N T) (point M) (point M') ≤ 4 * √(∑ i, (2 * ∑ j, |(T i j : ℝ)| + 4))

def graphRow (b : R) : Matrix Unit (Fin 2) R := .of fun _ => ![-b, 1]

def graphRows [DecidableEq m] (Q : R) (Ψ : Matrix m n R) : Matrix m (n ⊕ m) R := (-Ψ).fromCols (.diagonal fun _ => Q)

theorem freeRows_graphRow (b : R) : FreeRows (graphRow b) := fun c h =>
  funext fun _ => by simpa [graphRow, Matrix.vecMul, dotProduct] using congrFun h 1

omit [Fintype n] in
theorem freeRows_graphRows [DecidableEq m] {Q : R} (hQ : ∀ c, c * Q = 0 → c = 0) (Ψ : Matrix m n R) :
    FreeRows (graphRows Q Ψ) := fun c h =>
  funext fun i => hQ _ (by simpa [graphRows, mul_comm] using congrFun h (.inr i))

theorem freeRows_one [DecidableEq n] : FreeRows (1 : Matrix n n R) := by simp [FreeRows]

omit [Fintype n] in
theorem freeRows_empty : FreeRows (0 : Matrix Empty n R) := fun _ _ => Subsingleton.elim ..

variable (N) in
@[simps!] def line (c : ℤ) : (Fin 2 → ZMod N) →+ ZMod N := .mk' (fun v => v 1 - c * v 0) fun _ _ => by simp; ring

def Same {Ω : Type} [Finite Ω] [Nonempty Ω] (β : P.Pairing) (x x' : P.Point Ω) : Prop := ∀ y, β.pair y x = β.pair y x'

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {β : P.Pairing} {x x' x'' : P.Point Ω}

theorem Same.trans (h : Same β x x') (h' : Same β x' x'') : Same β x x'' := fun y => (h y).trans (h' y)

theorem Same.dis_eq_zero_of_same (h : Same β x x') : β.dis x x' = 0 := by
  have h1 := β.dis_sq_eq_norm_sq_add_sub_pair x x'
  have h2 := β.dis_sq_eq_norm_sq_add_sub_pair x' x
  have h3 := β.dis_sq_eq_norm_sq_add_sub_pair x x
  have h4 := β.dis_sq_eq_norm_sq_add_sub_pair x' x'
  rw [β.dis_self_eq_zero] at h3 h4
  exact sq_nonpos_iff _ |>.1 (by linarith [h x, h x', sq_nonneg (β.dis x' x)])

theorem Same.coneAdd_neg [β.IsLocal] (h : Same β x x') : Same β (x ∔ P.neg Ω) (x' ∔ P.neg Ω) := fun y => by
  rw [β.pair_coneAdd_neg, β.pair_coneAdd_neg, h y]

end

namespace Stacks

variable (W : Stacks R N P) (β : P.Pairing)

def solutionGroupPoint (M : Matrix m n R) : P.Point (n → ZMod N) := W.point M ∔ P.neg _

def loss (j : Fin 2) (b : R) : ℝ := β.pair (P.info fun v : Fin 2 → ZMod N => v j) (W.point (graphRow b))

def IsInt (b : R) (c : ℤ) : Prop := Same β (W.point (graphRow b)) (P.info (line N c))

def HasIntPart (b : R) (c : ℤ) : Prop :=
  ∃ β' : P.Pairing, β'.IsLocal ∧ (∀ y x : P.Point (Fin 2 → ZMod N), β.pair y x ≤ β'.pair y x) ∧ W.IsInt β' b c

theorem crude_one_eq_zero [DecidableEq n] : W.solutionGroupPoint (1 : Matrix n n R) = 0 := by
  rw [solutionGroupPoint, ← P.whole_coneAdd_neg]
  refine congrArg (· ∔ _) (eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_)
  rw [← Points.mass, W.mass_eq freeRows_one, W.norm_sq freeRows_one, P.norm_whole_sq]
  simp [two_mul]

theorem crude_empty_eq_neg : W.solutionGroupPoint (0 : Matrix Empty n R) = P.neg _ := by
  rw [solutionGroupPoint, show W.point (0 : Matrix Empty n R) = 0 by simpa using W.norm_sq (freeRows_empty (n := n)), zero_coneAdd]

theorem mass_crude_of_freeRows {M : Matrix m n R} (h : FreeRows M) :
    P.mass (W.solutionGroupPoint M) = -((Fintype.card n - Fintype.card m) * Real.log N) := by
  classical simp [solutionGroupPoint, P.mass_coneAdd, W.mass_eq h, P.mass_neg]; ring

theorem norm_crude_sq_of_freeRows {M : Matrix m n R} (h : FreeRows M) :
    ‖W.solutionGroupPoint M‖ ^ 2 = (Fintype.card n - Fintype.card m) * Real.log N := by
  classical
  rw [solutionGroupPoint, norm_coneAdd_sq, (P.splits _).inner_eq_neg, ← Points.mass, W.mass_eq h, W.norm_sq h, (P.isOpposite _).norm_eq,
    P.norm_whole_sq]
  simp; ring

end Stacks

end FontaineMazurTheory.Witt
