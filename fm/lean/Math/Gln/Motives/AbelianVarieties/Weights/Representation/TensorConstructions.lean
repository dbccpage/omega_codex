import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.Weights.Representation.NewtonIdentities

noncomputable section
namespace Weights.Rep
open Weights.Statement MvPolynomial Finset

variable {k G V U W : Type} [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {τ : Representation k G U} {τ' : Representation k G W} {P P' : MvPolynomial ℤ ℚ}

theorem isConstruction_self : IsConstruction (X 1) ρ ρ := fun σ => by simp

theorem isConstruction_trivial : IsConstruction 1 ρ (.trivial k G k) := fun σ => by
  exact (LinearMap.trace_one k k).trans (by simp)

def adams (m : ℤ) (P : MvPolynomial ℤ ℚ) : MvPolynomial ℤ ℚ := rename (m * ·) P

theorem aeval_adams (h : IsConstruction P ρ τ) (m : ℤ) (σ : G) :
    aeval (fun j : ℤ => LinearMap.trace k V (ρ (σ ^ j))) (adams m P) = τ.character (σ ^ m) := by
  simp only [adams, aeval_rename, Function.comp_def, zpow_mul]
  exact (h _).symm

variable [FiniteDimensional k U] [FiniteDimensional k W]

theorem isConstruction_prod (h : IsConstruction P ρ τ) (h' : IsConstruction P' ρ τ') :
    IsConstruction (P + P') ρ (τ.prod τ') := fun σ => by
  rw [map_add, ← h, ← h']
  exact LinearMap.trace_prodMap' _ _

theorem isConstruction_tprod (h : IsConstruction P ρ τ) (h' : IsConstruction P' ρ τ') :
    IsConstruction (P * P') ρ (τ.tprod τ') := fun σ => by
  rw [map_mul, ← h, ← h']
  exact congrFun (τ.char_tensor τ') σ

theorem isConstruction_dual (h : IsConstruction P ρ τ) : IsConstruction (adams (-1) P) ρ τ.dual := fun σ => by
  rw [aeval_adams h, zpow_neg_one]
  exact τ.char_dual σ

def extPoly (P : MvPolynomial ℤ ℚ) (n : ℕ) : MvPolynomial ℤ ℚ :=
  if n = 0 then 1 else C (n : ℚ)⁻¹ * ((-1) ^ (n + 1) *
    ∑ a ∈ antidiagonal n, if _ : a.1 < n then (-1) ^ a.1 * extPoly P a.1 * adams a.2 P else 0)

theorem isConstruction_extPow [IsAlgClosed k] (h : IsConstruction P ρ τ) (n : ℕ) :
    IsConstruction (extPoly P n) ρ (extPow τ n) := fun σ => by
  change (extPow τ n).character σ = _
  induction n using Nat.strong_induction_on with | _ n ih
  rw [extPoly]
  split_ifs with h0
  · rw [character_extPow, h0]
    simp [Multiset.esymm]
  rw [map_mul, aeval_C, map_inv₀, map_natCast, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 h0), newton_ext, sum_filter,
    map_mul, map_pow, map_neg, map_one, map_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  split_ifs with l
  · rw [map_mul, map_mul, aeval_adams h, ← ih _ l, map_pow, map_neg, map_one, zpow_natCast]
  · rw [map_zero]

end Weights.Rep
