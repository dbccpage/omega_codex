import projection_obstruction.dual_witness.DiscreteLinearSystem

/-!
  # DualWitness.ZeroGap
  Zero duality gap theorems, certificate optimality over feasible gauge configurations,
  and an explicit inhabited 3-edge triangle coboundary certificate.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.DualWitness

/-- Theorem: Zero Duality Gap implies exact numerical equality of primal and dual values. -/
theorem zero_gap_identity (primal dual : Int) (h : primal = dual) :
    primal - dual = 0 := by
  rw [h]
  exact Int.sub_self dual

/-- Theorem: Certificate optimality over all feasible gauge configurations `gamma : Fin k -> Int`.
    Given a valid `DualWitnessCertificateCore sys`, the certified gauge `cert.gammaStar` achieves
    the global minimum of `sys.primalObjective` across every competitor `gamma : Fin k -> Int`. -/
theorem certificate_optimality
    {m k : Nat}
    {sys : DiscreteLinearSystem m k}
    (cert : DualWitnessCertificateCore sys)
    (gamma : Fin k -> Int) :
    sys.primalObjective cert.gammaStar <= sys.primalObjective gamma := by
  rw [cert.zero_gap]
  exact cert.weak_duality gamma

/-- Explicit 3-vertex, 3-edge oriented triangle coboundary operator `M : (Fin 3 -> Int) -> (Fin 3 -> Int)`:
    `(M gamma)_0 = gamma_1 - gamma_0`,
    `(M gamma)_1 = gamma_2 - gamma_1`,
    `(M gamma)_2 = gamma_0 - gamma_2`. -/
def triangleCoboundary (gamma : Fin 3 -> Int) : Fin 3 -> Int
  | ⟨0, _⟩ => gamma ⟨1, by decide⟩ - gamma ⟨0, by decide⟩
  | ⟨1, _⟩ => gamma ⟨2, by decide⟩ - gamma ⟨1, by decide⟩
  | ⟨_, _⟩ => gamma ⟨0, by decide⟩ - gamma ⟨2, by decide⟩

/-- Explicit 3-edge triangle system with unit holonomy defect `K = (1, 0, 0)` and unit weights `w = (1, 1, 1)`. -/
def triangleSystem : DiscreteLinearSystem 3 3 where
  applyM := triangleCoboundary
  curvatureK := fun i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨_, _⟩ => 0
  weights := fun _ => 1

/-- Constant dual witness `Y = (1, 1, 1)` on the 3-edge triangle cycle. -/
def triangleWitnessY : Fin 3 -> Int := fun _ => 1

/-- Zero gauge `gammaStar = (0, 0, 0)` on the 3-edge triangle. -/
def triangleGammaStar : Fin 3 -> Int := fun _ => 0

/-- Theorem: The constant cycle witness `Y = (1, 1, 1)` annihilates the coboundary `triangleCoboundary gamma`
    for every vertex gauge `gamma : Fin 3 -> Int`:
    `<Y, M gamma> = (gamma_1 - gamma_0) + (gamma_2 - gamma_1) + (gamma_0 - gamma_2) = 0`. -/
theorem triangle_witness_is_cocycle (gamma : Fin 3 -> Int) :
    dotProduct triangleWitnessY (triangleSystem.applyM gamma) = 0 := by
  change (1 * (gamma ⟨1, by decide⟩ - gamma ⟨0, by decide⟩)) +
         ((1 * (gamma ⟨2, by decide⟩ - gamma ⟨1, by decide⟩)) +
         ((1 * (gamma ⟨0, by decide⟩ - gamma ⟨2, by decide⟩)) + 0)) = 0
  omega

/-- Theorem: Weak duality holds on the 3-edge triangle system for every feasible gauge `gamma : Fin 3 -> Int`:
    `1 = <Y, K> <= ||K - M gamma||_1`. -/
theorem triangle_weak_duality (gamma : Fin 3 -> Int) :
    triangleSystem.dualObjective triangleWitnessY <= triangleSystem.primalObjective gamma := by
  change
    (1 * 1 + ((1 * 0) + ((1 * 0) + 0))) <=
    (1 * Int.ofNat (Int.natAbs (1 - (gamma ⟨1, by decide⟩ - gamma ⟨0, by decide⟩))) +
      (1 * Int.ofNat (Int.natAbs (0 - (gamma ⟨2, by decide⟩ - gamma ⟨1, by decide⟩))) +
        (1 * Int.ofNat (Int.natAbs (0 - (gamma ⟨0, by decide⟩ - gamma ⟨2, by decide⟩))) + 0)))
  dsimp
  have h0 := Int.le_natAbs (a := 1 - (gamma ⟨1, by decide⟩ - gamma ⟨0, by decide⟩))
  have h1 := Int.le_natAbs (a := 0 - (gamma ⟨2, by decide⟩ - gamma ⟨1, by decide⟩))
  have h2 := Int.le_natAbs (a := 0 - (gamma ⟨0, by decide⟩ - gamma ⟨2, by decide⟩))
  omega

/-- Concrete inhabited `DualWitnessCertificateCore` for the 3-edge triangle coboundary system. -/
def triangleCertificate : DualWitnessCertificateCore triangleSystem where
  gammaStar := triangleGammaStar
  residualStar := triangleSystem.curvatureK
  witnessY := triangleWitnessY
  residual_consistent := by
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  dual_box_feasible := by
    intro _
    exact Nat.le_refl 1
  is_cocycle := triangle_witness_is_cocycle
  weak_duality := triangle_weak_duality
  zero_gap := by decide

/-- Recurrence theorem: Applying `certificate_optimality` to `triangleCertificate` certifies that
    no vertex gauge `gamma : Fin 3 -> Int` can reduce the triangle L1 holonomy defect below `1`. -/
theorem triangle_certificate_optimal (gamma : Fin 3 -> Int) :
    triangleSystem.primalObjective triangleCertificate.gammaStar <=
      triangleSystem.primalObjective gamma :=
  certificate_optimality triangleCertificate gamma

end ProjectionObstruction.DualWitness
