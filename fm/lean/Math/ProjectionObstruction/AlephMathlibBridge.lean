import Aleph.«0.4.1.6.0.SignedCoordinateGauge»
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
import ProjectionObstruction.GaugeCycleBridge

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
real norming-functional step from paper 030. The natural-number comparison is
`Aleph.MaximalGaugeEndpoint.direction_independence`.

`GaugeCycleBridge` compares `Aleph.CycleQuotient` with the normalized and
weighted real cost sets. An integer cochain supported on a single minimal
edge attains the corresponding real greatest lower bound after casting.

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

export GaugeCycleBridge
  (cast_natAbs hahn_banach_supplies_the_norming_functional finSum_cast finSumNat_cast
    circulation_of_integer_cochain singleEdge_cast l1Cost_eq_normalizedCycleCost weightedCost_eq_real
    integer_attainment_matches_real_glb integer_weighted_attainment_matches_real_glb)

def realL1 {k : Nat} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, |x i|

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

#print axioms real_l1_is_weighted
#print axioms absSum_eq_realL1
#print axioms quaternion_anticommutes_and_jordan_map_splits
#print axioms schatten_two_def
#print axioms square_cycle_coefficient
#print axioms manifold_chart_locally_injective

end ProjectionObstruction.AlephMathlibBridge
