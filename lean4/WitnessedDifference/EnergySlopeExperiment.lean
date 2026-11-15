import PrimitiveDifference
import ZeroEquivalence
import WitnessedDifference.BehavioralQuotient
import OmegaCodex.Presentation
import dag.derivations.«09_information».f2_minimum_polynomial.MinimumPolynomial

namespace OmegaCodexExperiment

open OmegaCodex.PrimitiveDifference
open OmegaCodex.ZeroEquivalence
open WitnessedDifference.BehavioralQuotient
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.LocalCalculus
open OmegaCodex.Presentation
open F2MinimumPolynomial

set_option warn.classDefReducibility false
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
  Lean.Grind.Semiring.nsmul Lean.Grind.Ring.zsmul
  Lean.Grind.Semiring.npow Lean.Grind.Field.zpow

/-- Univariate polynomial in momentum `p` at fixed position `q` for `H(q, p) = p^2 / (2m) + k q^2 / 2`. -/
def hamCoeffs (m k q : Q) : List Q :=
  [k * q * q / Q.ofInt 2, 0, (1 : Q) / (Q.ofInt 2 * m)]

/-- Exact polynomial derivative `S = ∂H/∂p` at fixed `q`, via DER-9133 (`F2MinimumPolynomial.polynomial_derivative`). -/
theorem fixture_polynomial_slope (m k q p : Q) :
    HasDerivAt (polynomial (hamCoeffs m k q)) p (polynomialDerivative (hamCoeffs m k q) p) :=
  F2MinimumPolynomial.polynomial_derivative (hamCoeffs m k q) p

def H0 : Q → Q := polynomial (hamCoeffs 1 1 0)
def S0 : Q → Q := polynomialDerivative (hamCoeffs 1 1 0)

def grid5P (i : Fin 5) : Q := Q.ofInt (Int.ofNat i.val - 2)
def pNeg1 : Fin 5 := ⟨1, by decide⟩
def pPos1 : Fin 5 := ⟨3, by decide⟩

theorem fixture_values_at_q0_m1_k1 :
    grid5P pNeg1 = (-1 : Q) ∧
    grid5P pPos1 = (1 : Q) ∧
    H0 (-1) = Q.mk ⟨1, 2, by decide⟩ ∧
    H0 1 = Q.mk ⟨1, 2, by decide⟩ ∧
    H0 (-1) = H0 1 ∧
    S0 (-1) = (-1 : Q) ∧
    S0 1 = (1 : Q) ∧
    S0 (-1) ≠ S0 1 := by
  decide

/-- DER-01: mapping Bool (`-1` vs `+1`) through `H0` creates a Push self-loop breaking irreflexivity. -/
def slotPairToGrid : Bool → Fin 5
  | false => pNeg1
  | true => pPos1

theorem fixture_two_slot_energy_collapse :
    S2 false true ∧
    ¬ Irrefl (Push S2 (fun b => H0 (grid5P (slotPairToGrid b)))) := by
  refine ⟨by decide, ?_⟩
  exact identified_witness_violates_irrefl (r := S2) (a := false) (b := true) (by decide)
    (fun b => H0 (grid5P (slotPairToGrid b))) (by decide)

/-- DER-05: Kernel induced by energy differences `H0 x - H0 y` on the 5-point grid `-2..2`. -/
def energyKernel5 : Kernel (Fin 5) Q where
  δ x y := H0 (grid5P x) - H0 (grid5P y)
  Zero v := v = 0
  zero_refl := fun x => (by revert x; decide : ∀ x : Fin 5, H0 (grid5P x) - H0 (grid5P x) = 0) x
  zero_symm := fun x y h =>
    (by decide : ∀ a b : Fin 5, H0 (grid5P a) - H0 (grid5P b) = 0 → H0 (grid5P b) - H0 (grid5P a) = 0) x y h
  zero_trans := fun x y z hxy hyz =>
    (by decide : ∀ a b c : Fin 5, H0 (grid5P a) - H0 (grid5P b) = 0 →
      H0 (grid5P b) - H0 (grid5P c) = 0 → H0 (grid5P a) - H0 (grid5P c) = 0) x y z hxy hyz

theorem fixture_slope_not_recoverable_from_energy_quotient :
    ¬ UnaryDescends (zeroSetoid energyKernel5) (fun x => S0 (grid5P x)) := by
  apply unary_no_factor_of_witness (zeroSetoid energyKernel5) (fun x => S0 (grid5P x))
    (x := pNeg1) (y := pPos1)
  · change H0 (grid5P pNeg1) - H0 (grid5P pPos1) = 0
    decide
  · decide

theorem fixture_pair_obstruction_H_vs_HS :
    UnaryDescends (zeroSetoid energyKernel5) (fun x => H0 (grid5P x)) ∧
    ¬ UnaryDescends (zeroSetoid energyKernel5) (fun x => (H0 (grid5P x), S0 (grid5P x))) := by
  refine localGreenGlobalRed_pair_obstruction (zeroSetoid energyKernel5)
    (fun x => H0 (grid5P x)) (fun x => S0 (grid5P x)) ?_
    (x := pNeg1) (y := pPos1) ?_ (by decide)
  · exact (by decide : ∀ a b : Fin 5, H0 (grid5P a) - H0 (grid5P b) = 0 → H0 (grid5P a) = H0 (grid5P b))
  · change H0 (grid5P pNeg1) - H0 (grid5P pPos1) = 0
    decide

/-- DER-39 / DER-600: identity update never separates `p = -1` from `p = +1` under `H`. -/
def presH_id : Presentation Unit Q where
  State := Fin 5
  act := fun _ x => x
  observe := fun x => H0 (grid5P x)

theorem presH_id_run (word : List Unit) (x : Fin 5) :
    OmegaCodex.Presentation.run presH_id word x = x := by
  induction word generalizing x with
  | nil => rfl
  | cons _ w ih => exact ih x

theorem fixture_identity_never_separates :
    Same (⟨presH_id, pNeg1⟩ : Pointed Unit Q) ⟨presH_id, pPos1⟩ ∧
    BehavioralEq presH_id.act presH_id.observe pNeg1 pPos1 := by
  have hSame : Same (⟨presH_id, pNeg1⟩ : Pointed Unit Q) ⟨presH_id, pPos1⟩ := by
    apply (same_iff _ _).mpr
    intro word
    show presH_id.observe (OmegaCodex.Presentation.run presH_id word pNeg1) =
      presH_id.observe (OmegaCodex.Presentation.run presH_id word pPos1)
    rw [presH_id_run, presH_id_run]
    decide
  exact ⟨hSame, (same_iff_behavioralEq presH_id pNeg1 pPos1).mp hSame⟩

/-- Shift `p ↦ min(p + 1, 2)` on the 5-point grid `-2..2`. -/
def shift5 (i : Fin 5) : Fin 5 :=
  if h : i.val + 1 < 5 then ⟨i.val + 1, h⟩ else ⟨4, by decide⟩

def presH_shift : Presentation Unit Q where
  State := Fin 5
  act := fun _ => shift5
  observe := fun x => H0 (grid5P x)

theorem fixture_one_shift_separates_shortest :
    OmegaCodex.Presentation.emit presH_shift pNeg1 [] =
      OmegaCodex.Presentation.emit presH_shift pPos1 [] ∧
    OmegaCodex.Presentation.emit presH_shift pNeg1 [()] ≠
      OmegaCodex.Presentation.emit presH_shift pPos1 [()] ∧
    ¬ Same (⟨presH_shift, pNeg1⟩ : Pointed Unit Q) ⟨presH_shift, pPos1⟩ ∧
    (∀ word : List Unit, word.length < 1 →
      OmegaCodex.Presentation.emit presH_shift pNeg1 word =
        OmegaCodex.Presentation.emit presH_shift pPos1 word) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hSame
    have hw := congrFun hSame [()]
    exact (by decide : OmegaCodex.Presentation.emit presH_shift pNeg1 [()] ≠
      OmegaCodex.Presentation.emit presH_shift pPos1 [()]) hw
  · intro word hlen
    cases word with
    | nil => decide
    | cons _ _ => simp at hlen

/-- Generic DER-600 compression pullback equivalence. -/
theorem compression_pullback_behavioralEq_iff
    {Context : Type 0} {Readout : Type 0}
    {P Q : Presentation.{0, 0, 0} Context Readout}
    (f : Compression P Q) (x y : P.State) :
    BehavioralEq Q.act Q.observe (f.map x) (f.map y) ↔
      BehavioralEq P.act P.observe x y := by
  rw [← same_iff_behavioralEq Q (f.map x) (f.map y)]
  rw [← same_iff_behavioralEq P x y]
  exact Compression.preserves_same f f x y

end OmegaCodexExperiment

#print axioms OmegaCodexExperiment.fixture_polynomial_slope
#print axioms OmegaCodexExperiment.fixture_values_at_q0_m1_k1
#print axioms OmegaCodexExperiment.fixture_two_slot_energy_collapse
#print axioms OmegaCodexExperiment.fixture_slope_not_recoverable_from_energy_quotient
#print axioms OmegaCodexExperiment.fixture_pair_obstruction_H_vs_HS
#print axioms OmegaCodexExperiment.fixture_identity_never_separates
#print axioms OmegaCodexExperiment.fixture_one_shift_separates_shortest
#print axioms OmegaCodexExperiment.compression_pullback_behavioralEq_iff
