import Aleph.«0.4.1.6.0.SignedCoordinateGauge»
import Aleph.«0.4.1.12.2.CycleQuotient»
import Aleph.«0.4.1.8.0.AlternatingRing»
import Aleph.«0.4.2.4.0.LipschitzDefect»
import Aleph.«0.4.2.7.0.SpectralSchatten»
import Aleph.«0.4.2.9.0.JordanQuaternion»
import Analysis.KadisonKastler.Jordan
import Analysis.Matrix.Holder
import Geometry.WeakHessian.Calculus.DerivSinSubMul
import GroupTheory.PolycyclicRecognition.Geometry.ManifoldLocalCoordinates
import GroupTheory.PolycyclicRecognition.Geometry.RealLieJordanDecomposition
import Imported.CoordinateWiseAdditivity.Gs003CoordinateL1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import ProjectionObstruction.GaugeClassificationMathlib

/-!
# Mathlib bridge from the Init Aleph cores

Aleph stays Init-only. This module lives in the Math package and imports both
sides. It is built by `fm/lean/Math/aleph_mathlib_bridge`, which requires the
same Mathlib pin as `fm/lean/Math/lakefile.lean`. The module is also a root of
the `projection_obstruction` library there.

The real coordinate theorem is `PaperGS003.coord_real_l1_weighted_sum`.
The Jordan orientation theorem is
`OAI.KadisonKastler.PreservesJordan.multiplicative_or_antimultiplicative`.
The real Lie–Jordan splitting is
`OAI.PolycyclicRecognition.real_lie_jordan_decomposition`.
The Schatten function is `OAI.CoordinateSweeps.TraceHolder.schatten`.
The manifold chart theorem is
`OAI.PolycyclicRecognition.locally_injective_open_of_manifold_mfderiv_equiv`.
The sine calculus lemma is `OAI.WeakHessian.sin_sub_mul_cos_nonneg`.

`cycleSinePower` defines the analytic factor of the ring formula. The
coefficient identities transport the square and hexagon prefactors into ℝ.
The purity-gap equation also needs a physical model and its contraction proof.
The double-angle step `sin(2t) cos(2t) = sin(4t) / 2` is the identity used
inside `Probability.ParisiFinite.PhysicalGate`.

`GaugeClassificationMathlib.norming_functional_from_hahn_banach` is the
Hahn–Banach step for papers 030 and 040. The natural-number comparison is
`Aleph.MaximalGaugeEndpoint.direction_independence`.

`integer_attainment_matches_real_glb` places the integer attainment theorem
`Aleph.CycleQuotient.normalized_cycle_quotient` next to the real `IsGLB`
`GaugeClassificationMathlib.normalized_cycle_quotient`. The single integer
edge casts to the real greatest lower bound. The weighted form is
`integer_weighted_attainment_matches_real_glb`.

AuthorityEffect: None.
-/

noncomputable section

namespace ProjectionObstruction.AlephMathlibBridge

open Aleph.SignedCoordinateGauge
open Aleph.AlternatingRing
open Aleph.SpectralSchatten
open Aleph.JordanQuaternion
open PaperGS003
open scoped Manifold ContDiff Topology

def realL1 {k : Nat} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, |x i|

theorem cast_natAbs (z : Int) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem realBasis_norm {k : Nat} (i : Fin k) : realL1 (realBasis i) = 1 := by
  unfold realL1 realBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem ray_norm {k : Nat} (i : Fin k) (r : ℝ) :
    realL1 (fun j => if j = i then r else 0) = |r| := by
  unfold realL1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

def realL1Axioms (k : Nat) : CoordRealL1Axioms k where
  ν := realL1
  nonneg := fun x => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  map_zero := by
    simp [realL1]
  disjoint_add := fun x y h => by
    unfold realL1
    have hsplit : ∀ i : Fin k, |x i + y i| = |x i| + |y i| := by
      intro i
      rcases h i with hx | hy
      · simp [hx]
      · simp [hy]
    simp_rw [hsplit]
    exact Finset.sum_add_distrib
  coord_hom := fun i r => by
    rw [ray_norm, realBasis_norm]
    simp
  basis_equal := fun i j => by
    rw [realBasis_norm, realBasis_norm]

theorem real_l1_is_weighted {k : Nat} (x : Fin k → ℝ) :
    realL1 x = ∑ i : Fin k, |x i| * realL1 (realBasis i) :=
  coord_real_l1_weighted_sum (realL1Axioms k) x

theorem absSum_eq_realL1 {n : Nat} (x : Fin n → Int) :
    (absSum x : ℝ) = realL1 (fun i => (x i : ℝ)) := by
  induction n with
  | zero =>
    simp [absSum, realL1]
  | succ n ih =>
    rw [absSum]
    rw [Nat.cast_add, cast_natAbs, ih]
    unfold realL1
    rw [Fin.sum_univ_castSucc]
    rw [add_comm]

theorem quaternion_anticommutes_and_jordan_map_splits
    {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (θ : A →ₗ[ℂ] B) (hθ : OAI.KadisonKastler.PreservesJordan θ)
    (hsurj : Function.Surjective θ) (hprime : OAI.KadisonKastler.IsPrimeAlgebra B) :
    mul qi qj ≠ mul qj qi ∧
      ((∀ a b : A, θ (a * b) = θ a * θ b) ∨ (∀ a b : A, θ (a * b) = θ b * θ a)) :=
  And.intro non_abelian
    (hθ.multiplicative_or_antimultiplicative hsurj hprime)

theorem quaternion_defect_and_real_lie_split
    {L : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (A : L ≃ₗ⁅ℝ⁆ L) :
    And (curvatureDefect commutatorLoop = 2)
      (∃ S U : L ≃ₗ⁅ℝ⁆ L,
        Module.End.IsSemisimple S.toLinearMap ∧
          IsNilpotent (U.toLinearMap - 1) ∧
            Commute S.toLinearMap U.toLinearMap ∧
              A.toLinearMap = S.toLinearMap * U.toLinearMap) :=
  And.intro commutator_defect (OAI.PolycyclicRecognition.real_lie_jordan_decomposition A)

theorem schatten_two_def {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    OAI.CoordinateSweeps.TraceHolder.schatten 2 A =
      OAI.CoordinateSweeps.TraceHolder.singularMass 2 A ^ ((2 : ℝ)⁻¹) := by
  unfold OAI.CoordinateSweeps.TraceHolder.schatten
  rfl

theorem integer_profile_is_squared_mass :
    (schatten2Sq (directSum { vals := [3] } { vals := [4] }) : ℝ) =
      (3 : ℝ) ^ 2 + (4 : ℝ) ^ 2 := by
  have h : schatten2Sq (directSum { vals := [3] } { vals := [4] }) = 25 := by decide
  rw [h]
  norm_num

def cycleSinePower (ℓ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (4 * θ) ^ ℓ

theorem double_angle_is_half_sine (θ : ℝ) :
    Real.sin (2 * θ) * Real.cos (2 * θ) = cycleSinePower 1 θ / 2 := by
  unfold cycleSinePower
  rw [pow_one]
  have h : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    simpa [show 2 * (2 * θ) = 4 * θ by ring] using Real.sin_two_mul (2 * θ)
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [h]
  ring

theorem square_prefactor_is_eighth :
    ((prefactorNum 4 : ℤ) : ℝ) / ((prefactorDen 4 : ℕ) : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by
  rw [square_prefactor.1, square_prefactor.2]
  norm_num

theorem hexagon_prefactor_is_signed_thirty_second :
    ((prefactorNum 6 : ℤ) : ℝ) / ((prefactorDen 6 : ℕ) : ℝ) =
      -((2 : ℝ) ^ (-(5 : ℤ))) := by
  rw [hexagon_prefactor.1, hexagon_prefactor.2]
  norm_num

theorem square_cycle_coefficient (θ : ℝ) :
    ((prefactorNum 4 : ℤ) : ℝ) / ((prefactorDen 4 : ℕ) : ℝ) * cycleSinePower 4 θ =
      (2 : ℝ) ^ (-(3 : ℤ)) * Real.sin (4 * θ) ^ 4 := by
  rw [square_prefactor_is_eighth]
  unfold cycleSinePower
  ring

theorem sine_minus_linear_nonneg {x : ℝ} (hx : 0 ≤ x) (hpi : x ≤ Real.pi) :
    0 ≤ Real.sin x - x * Real.cos x :=
  OAI.WeakHessian.sin_sub_mul_cos_nonneg hx hpi

theorem manifold_chart_locally_injective
    {E F H M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) ∞ N]
    {f : M → N} {x : M} (d : E ≃L[ℝ] F) (hIrange : Set.range I = Set.univ)
    (hf : ContMDiffAt I (𝓘(ℝ, F)) ∞ f x)
    (hd : HasMFDerivAt I (𝓘(ℝ, F)) f x d.toContinuousLinearMap) :
    (∃ U ∈ nhds x, Set.InjOn f U) ∧ Filter.map f (nhds x) = nhds (f x) :=
  OAI.PolycyclicRecognition.locally_injective_open_of_manifold_mfderiv_equiv
    d hIrange hf hd

theorem real_retraction_constant (ε : ℝ) : (1 + 2) * ε = 3 * ε := by
  ring

theorem nat_transfer_uses_constant_three {E : Type} (D : Aleph.LipschitzDefect.Dist E)
    (P : E → E) (ρ σ : E)
    (hLip : D.dist (P ρ) (P σ) ≤ 2 * D.dist ρ σ) :
    Aleph.LipschitzDefect.defect D P σ ≤
      Aleph.LipschitzDefect.defect D P ρ + 3 * D.dist ρ σ :=
  Aleph.LipschitzDefect.transfer_K_three D P ρ σ hLip

theorem hahn_banach_supplies_the_norming_functional
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V) (hu : ‖u‖ = 1) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ f u = 1 :=
  GaugeClassificationMathlib.norming_functional_from_hahn_banach u hu

open scoped BigOperators

theorem finSum_cast {n : Nat} (η : Fin n → Int) :
    (Aleph.CycleQuotient.finSum η : ℝ) = ∑ i : Fin n, (η i : ℝ) := by
  induction n with
  | zero => simp [Aleph.CycleQuotient.finSum]
  | succ n ih =>
    rw [Aleph.CycleQuotient.finSum, Int.cast_add, ih, Fin.sum_univ_succ]

theorem finSumNat_cast {n : Nat} (f : Fin n → Nat) :
    (Aleph.CycleQuotient.finSumNat f : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  induction n with
  | zero => simp [Aleph.CycleQuotient.finSumNat]
  | succ n ih =>
    rw [Aleph.CycleQuotient.finSumNat, Nat.cast_add, ih, Fin.sum_univ_succ]

theorem circulation_of_integer_cochain {n : Nat} (η : Fin n → Int) :
    GaugeClassificationMathlib.cycleCirculation (fun e : Fin n => (η e : ℝ)) =
      (Aleph.CycleQuotient.finSum η : ℝ) := by
  unfold GaugeClassificationMathlib.cycleCirculation
  exact (finSum_cast η).symm

theorem l1Cost_eq_normalizedCycleCost {n : Nat} (η : Fin n → Int) :
    (Aleph.CycleQuotient.l1Cost η : ℝ) =
      GaugeClassificationMathlib.normalizedCycleCost (fun e : Fin n => (η e : ℝ)) := by
  rw [Aleph.CycleQuotient.l1Cost, finSumNat_cast]
  unfold GaugeClassificationMathlib.normalizedCycleCost
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [cast_natAbs, Real.norm_eq_abs]

theorem integer_attainment_matches_real_glb {n : Nat} (e0 : Fin n) (S : Int) :
    IsGLB
        (GaugeClassificationMathlib.normalizedCycleCostSet (E := Fin n) (S : ℝ))
        ‖(S : ℝ)‖ ∧
      (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        ‖(S : ℝ)‖ ≤ (Aleph.CycleQuotient.l1Cost η : ℝ)) ∧
      (Aleph.CycleQuotient.l1Cost (Aleph.CycleQuotient.singleEdge e0 S) : ℝ) =
        ‖(S : ℝ)‖ := by
  refine ⟨GaugeClassificationMathlib.normalized_cycle_quotient e0 (S : ℝ), ?_, ?_⟩
  · intro η hη
    have hnat := (Aleph.CycleQuotient.normalized_cycle_quotient e0 S).1 η hη
    have hcast : (S.natAbs : ℝ) ≤ (Aleph.CycleQuotient.l1Cost η : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [cast_natAbs, Real.norm_eq_abs] using hcast
  · rw [Aleph.CycleQuotient.l1Cost_singleEdge, cast_natAbs, Real.norm_eq_abs]

theorem weightedCost_eq_real {n : Nat} (w : Fin n → Nat) (η : Fin n → Int) :
    (Aleph.CycleQuotient.weightedCost w η : ℝ) =
      GaugeClassificationMathlib.weightedCycleCost (fun e => (w e : ℝ))
        (fun e => (η e : ℝ)) := by
  rw [Aleph.CycleQuotient.weightedCost, finSumNat_cast]
  unfold GaugeClassificationMathlib.weightedCycleCost
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Nat.cast_mul, cast_natAbs, Real.norm_eq_abs]

theorem integer_weighted_attainment_matches_real_glb
    {n : Nat} (w : Fin n → Nat) (eMin : Fin n) (S : Int)
    (hmin : ∀ e, w eMin ≤ w e) :
    IsGLB
        (GaugeClassificationMathlib.cycleCostSet (fun e => (w e : ℝ)) (S : ℝ))
        ((w eMin : ℝ) * ‖(S : ℝ)‖) ∧
      (∀ η : Fin n → Int, Aleph.CycleQuotient.finSum η = S →
        (w eMin : ℝ) * ‖(S : ℝ)‖ ≤ (Aleph.CycleQuotient.weightedCost w η : ℝ)) ∧
      (Aleph.CycleQuotient.weightedCost w (Aleph.CycleQuotient.singleEdge eMin S) : ℝ) =
        (w eMin : ℝ) * ‖(S : ℝ)‖ := by
  have hnonneg : 0 ≤ (w eMin : ℝ) := Nat.cast_nonneg _
  have hminR : ∀ e, (w eMin : ℝ) ≤ (w e : ℝ) := fun e => Nat.cast_le.mpr (hmin e)
  refine ⟨GaugeClassificationMathlib.weighted_cycle_quotient _ eMin (S : ℝ) hnonneg hminR, ?_, ?_⟩
  · intro η hη
    have hnat := (Aleph.CycleQuotient.weighted_cycle_quotient w eMin S hmin).1 η hη
    have hcast :
        ((w eMin * S.natAbs : Nat) : ℝ) ≤
          (Aleph.CycleQuotient.weightedCost w η : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, cast_natAbs] at hcast
    rw [Real.norm_eq_abs]
    exact hcast
  · have h := Aleph.CycleQuotient.weightedCost_singleEdge w eMin S
    have hcast :
        (Aleph.CycleQuotient.weightedCost w (Aleph.CycleQuotient.singleEdge eMin S) : ℝ) =
          ((w eMin * S.natAbs : Nat) : ℝ) :=
      congrArg (fun k : Nat => (k : ℝ)) h
    rw [hcast, Nat.cast_mul, cast_natAbs]
    rw [Real.norm_eq_abs]

#print axioms real_l1_is_weighted
#print axioms hahn_banach_supplies_the_norming_functional
#print axioms integer_attainment_matches_real_glb
#print axioms integer_weighted_attainment_matches_real_glb
#print axioms absSum_eq_realL1
#print axioms quaternion_anticommutes_and_jordan_map_splits
#print axioms schatten_two_def
#print axioms square_cycle_coefficient
#print axioms manifold_chart_locally_injective

end ProjectionObstruction.AlephMathlibBridge
