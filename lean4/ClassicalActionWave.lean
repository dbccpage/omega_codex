/-!
# Finite branch sums for the classical-action wave

Source: TFQM f80d98a507de34edfb3e77527ffd59ffc73ae73b,
lean4/ClassicalActionWave.lean (TFQ-2626). The four branch-sum statements are
preserved, with direct additive proofs in place of the source proof tactics.
The residual is doubled and uses one supplied spatial derivation.
-/

namespace ClassicalActionWave

/-- A derivation of a commutative ring: an additive map obeying the Leibniz rule. -/
structure Derivation (R : Type) [Lean.Grind.CommRing R] where
  /-- The underlying map. -/
  toFun : R → R
  /-- Additivity. -/
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  /-- The Leibniz rule. -/
  map_mul : ∀ x y, toFun (x * y) = toFun x * y + x * toFun y

instance {R : Type} [Lean.Grind.CommRing R] : CoeFun (Derivation R) (fun _ => R → R) :=
  ⟨Derivation.toFun⟩

open Lean.Grind

variable {R : Type} [Lean.Grind.CommRing R]

/-- Twice the Schrödinger residual `i ħ ∂t ψ + (ħ² / 2m) ∂x² ψ − V ψ`. -/
def schrodingerResidual (Dt Dx : Derivation R) (I h mi V ψ : R) : R :=
  2 * I * h * Dt ψ + h * h * mi * Dx (Dx ψ) - 2 * V * ψ

/-- Sum over branches: the Schrödinger residual is additive, so a finite sum of branch waves
solves the equation whenever every branch wave does (the paper's Theorem 3.2 step). -/
theorem residual_add {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V ψ χ : R) :
    schrodingerResidual Dt Dx I h mi V (ψ + χ)
      = schrodingerResidual Dt Dx I h mi V ψ + schrodingerResidual Dt Dx I h mi V χ := by
  letI : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
  letI : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩
  simp only [schrodingerResidual, Derivation.map_add, Semiring.left_distrib,
    Ring.sub_eq_add_neg, AddCommGroup.neg_add]
  ac_rfl

/-- The same additivity for a finite list of branch waves. -/
theorem residual_sum {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0)
      = ψs.foldr (fun ψ acc => schrodingerResidual Dt Dx I h mi V ψ + acc) 0 := by
  induction ψs with
  | nil =>
    have h0 : ∀ D : Derivation R, D 0 = 0 := by
      intro D
      have h := congrArg (fun x => -(D 0) + x) (D.map_add 0 0)
      simpa only [Semiring.add_zero, Ring.neg_add_cancel, ← Semiring.add_assoc,
        AddCommMonoid.zero_add] using h.symm
    simp only [List.foldr_nil, schrodingerResidual, h0, Semiring.mul_zero,
      Semiring.add_zero, Ring.sub_eq_add_neg, AddCommGroup.neg_zero]
  | cons ψ rest ih =>
    simp only [List.foldr_cons]
    rw [residual_add, ih]

/-- A finite branch sum solves the Schrödinger equation when every branch wave does. -/
theorem branch_sum_solves {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R)
    (hψ : ∀ ψ ∈ ψs, schrodingerResidual Dt Dx I h mi V ψ = 0) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0) = 0 := by
  rw [residual_sum]
  induction ψs with
  | nil => rfl
  | cons ψ rest ih =>
    simp only [List.foldr_cons]
    rw [hψ ψ (List.mem_cons_self ..), ih (fun χ hχ => hψ χ (List.mem_cons_of_mem _ hχ)),
      AddCommMonoid.zero_add]

/-- Exactness of a finite branch sum is equivalent to the vanishing of the sum of the branch
residuals. Branch residuals may cancel, so this does not require every branch to be exact:
exactness of every branch is sufficient (`branch_sum_solves`) but not necessary. -/
theorem branch_sum_solves_iff {R : Type} [Lean.Grind.CommRing R] (Dt Dx : Derivation R)
    (I h mi V : R) (ψs : List R) :
    schrodingerResidual Dt Dx I h mi V (ψs.foldr (· + ·) 0) = 0 ↔
      ψs.foldr (fun ψ acc => schrodingerResidual Dt Dx I h mi V ψ + acc) 0 = 0 := by
  rw [residual_sum]

end ClassicalActionWave
